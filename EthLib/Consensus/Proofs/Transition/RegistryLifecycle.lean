module

public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.EpochParticipation
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.AttestingSetUpdate
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: the lifecycle of a validator, at every fork

A validator keeps its index in the registry for the life of the chain.

An assigned activation or exit epoch stays exactly the same.

The registry also never shrinks.

Block operations leave a validator that they append with no activation or exit epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork}
  {state after : BeaconState preset fork}

/-- One validator, later in its life.

An activation or exit epoch that was assigned stays exactly the same. -/
structure ValidatorLifecycle (validator later : Validator) : Prop where
  activationEpoch : validator.activationEpoch ≠ FAR_FUTURE_EPOCH →
    later.activationEpoch = validator.activationEpoch
  exitEpoch : validator.exitEpoch ≠ FAR_FUTURE_EPOCH → later.exitEpoch = validator.exitEpoch

theorem ValidatorLifecycle.refl (validator : Validator) : ValidatorLifecycle validator validator :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem ValidatorLifecycle.trans {first second third : Validator}
    (one : ValidatorLifecycle first second) (two : ValidatorLifecycle second third) :
    ValidatorLifecycle first third where
  activationEpoch set := by
    have same := one.activationEpoch set
    exact (two.activationEpoch (same ▸ set)).trans same
  exitEpoch set := by
    have same := one.exitEpoch set
    exact (two.exitEpoch (same ▸ set)).trans same

/-- Each validator after a step is the one before it at its index.

It has the same key, effective balance and largest effective balance.

Any assigned epoch is unchanged, and it is unslashed only if it was unslashed. -/
def RegistryEntriesKept (u v : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (w : Validator), v.validators.data[i]? = some w → ∃ old,
    u.validators.data[i]? = some old ∧ w.pubkey = old.pubkey ∧
      w.effectiveBalance = old.effectiveBalance ∧
      withdrawalMaxEffectiveBalance preset fork w =
        withdrawalMaxEffectiveBalance preset fork old ∧
      (w.slashed = false → old.slashed = false) ∧ ValidatorLifecycle old w

/-- The registry of a later state, which may be of a later fork.

It is at least as long.

Each existing validator remains at its index, with its assigned epochs unchanged. -/
structure RegistryLifecycle {fork' : Base.Fork} (state : BeaconState preset fork)
    (after : BeaconState preset fork') : Prop where
  size_le : state.validators.data.size ≤ after.validators.data.size
  validators : ∀ (index : Nat) (validator : Validator),
    state.validators.data[index]? = some validator →
      ∃ later, after.validators.data[index]? = some later ∧ ValidatorLifecycle validator later

namespace RegistryLifecycle

theorem refl (state : BeaconState preset fork) : RegistryLifecycle state state :=
  ⟨Nat.le_refl _, fun _ validator found => ⟨validator, found, .refl validator⟩⟩

theorem trans {fork' fork'' : Base.Fork} {first : BeaconState preset fork}
    {second : BeaconState preset fork'} {third : BeaconState preset fork''}
    (one : RegistryLifecycle first second) (two : RegistryLifecycle second third) :
    RegistryLifecycle first third where
  size_le := Nat.le_trans one.size_le two.size_le
  validators index validator found := by
    obtain ⟨middle, middleFound, oneStep⟩ := one.validators index validator found
    obtain ⟨later, laterFound, twoStep⟩ := two.validators index middle middleFound
    exact ⟨later, laterFound, oneStep.trans twoStep⟩

/-- A state with the same validators, of any fork. -/
theorem of_data {fork' : Base.Fork} {after : BeaconState preset fork'}
    (same : after.validators.data = state.validators.data) : RegistryLifecycle state after :=
  ⟨Nat.le_of_eq (by rw [same]), fun index validator found =>
    ⟨validator, by rw [same]; exact found, .refl _⟩⟩

/-- Appending a validator does not change any existing entry. -/
theorem append {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    RegistryLifecycle state after where
  size_le := by simp [added]
  validators index old found := by
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    refine ⟨old, ?_, .refl _⟩
    simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

/-- A fold whose every step keeps the lifecycle keeps it. -/
theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (kept : ∀ s x s', step s x = .ok s' → RegistryLifecycle s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : RegistryLifecycle state after :=
  foldlM_ok_invariant (RegistryLifecycle state)
    (fun _ _ _ before ok => before.trans (kept _ _ _ ok)) (.refl state) computed

/-- Replacing a validator by itself later in its life. -/
theorem putValidator {index : Nat} {validator : Validator}
    (inside : index < state.validators.data.size)
    (step : ValidatorLifecycle state.validators.data[index] validator) :
    RegistryLifecycle state (state.putValidator index inside validator) where
  size_le := by simp [BeaconState.putValidator]
  validators other old found := by
    simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set]
    split
    · rename_i same
      subst same
      have equal : state.validators.data[index] = old := by
        rw [Array.getElem?_eq_getElem inside] at found
        exact Option.some.inj found
      exact ⟨validator, by simp, equal ▸ step⟩
    · exact ⟨old, found, .refl _⟩

theorem setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (step : ValidatorLifecycle old validator) : RegistryLifecycle state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine putValidator inside ?_
  have read : state.validators.data[index.toNat]? = some old := by
    unfold getValidator at found
    split at found
    · rename_i read
      cases found
      exact read
    · cases found
  rw [Array.getElem?_eq_getElem inside] at read
  exact Option.some.inj read ▸ step

/-- Replacing a validator at its natural-number position. -/
theorem setValidatorAt {position : Nat} {old validator : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position validator = .ok after)
    (step : ValidatorLifecycle old validator) :
    RegistryLifecycle state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  exact putValidator inside (oldEq ▸ step)

theorem increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : RegistryLifecycle state after :=
  of_data (by rw [increaseBalance_validators computed])

theorem decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : RegistryLifecycle state after :=
  of_data (by rw [decreaseBalance_validators computed])

end RegistryLifecycle

/-- The registry of a later state, for the validators that have an assigned exit.

It is at least as long.

Each existing validator with an assigned exit remains at its index, with its epochs unchanged.

It holds for every epoch stage at every fork. -/
structure FiniteExitLifecycle {fork' : Base.Fork} (state : BeaconState preset fork)
    (after : BeaconState preset fork') : Prop where
  size_le : state.validators.data.size ≤ after.validators.data.size
  validators : ∀ (index : Nat) (validator : Validator),
    state.validators.data[index]? = some validator → validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      ∃ later, after.validators.data[index]? = some later ∧ ValidatorLifecycle validator later

namespace FiniteExitLifecycle

theorem refl (state : BeaconState preset fork) : FiniteExitLifecycle state state :=
  ⟨Nat.le_refl _, fun _ validator found _ => ⟨validator, found, .refl validator⟩⟩

theorem trans {fork' fork'' : Base.Fork} {first : BeaconState preset fork}
    {second : BeaconState preset fork'} {third : BeaconState preset fork''}
    (one : FiniteExitLifecycle first second) (two : FiniteExitLifecycle second third) :
    FiniteExitLifecycle first third where
  size_le := Nat.le_trans one.size_le two.size_le
  validators index validator found assigned := by
    obtain ⟨middle, middleFound, oneStep⟩ := one.validators index validator found assigned
    obtain ⟨later, laterFound, twoStep⟩ := two.validators index middle middleFound
      (by rw [oneStep.exitEpoch assigned]; exact assigned)
    exact ⟨later, laterFound, oneStep.trans twoStep⟩

end FiniteExitLifecycle

/-- A lifecycle of the whole registry is one of its validators with an assigned exit. -/
theorem RegistryLifecycle.finiteExit {fork' : Base.Fork} {after : BeaconState preset fork'}
    (life : RegistryLifecycle state after) : FiniteExitLifecycle state after :=
  ⟨life.size_le, fun index validator found _ => life.validators index validator found⟩

/-- Every epoch stage keeps the slot. -/
theorem EpochStage.Edge.slot_eq {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t) : t.slot = s.slot := by
  have computed := EpochStage.action_cases.mpr edge
  by_cases ordinary : stage ≠ .justification ∧ stage ≠ .payments ∧
      stage ≠ .participation ∧ stage ≠ .pendingDeposits
  · exact (mutatorEpochFrameLaws.toEpochStepLaws.epochEdge ordinary computed).toFrame.slot
  cases stage
  case justification => exact processJustificationAndFinalization_slot edge
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
    · cases edge; rfl
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · cases edge; rfl
    · exact (frame_processParticipationRecordUpdates edge).slot
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact (mutatorEpochFrameLaws.processPendingDepositsAtFork edge).toFrame.slot
    · cases edge; rfl
  all_goals simp at ordinary

/-- An epoch stage keeps five fields, unless it is one of six stages.

Those are the rewards, the registry, slashings, both pending stages and effective balances.

The fields are the validators, balances, pending consolidations, deposit carry and slot. -/
theorem EpochStage.Edge.records {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .rewards ∧ stage ≠ .registry ∧ stage ≠ .slashings ∧
      stage ≠ .pendingDeposits ∧ stage ≠ .pendingConsolidations ∧
      stage ≠ .effectiveBalances) :
    t.validators = s.validators ∧ t.balances = s.balances ∧
      t.pendingConsolidations = s.pendingConsolidations ∧
      t.depositBalanceToConsume = s.depositBalanceToConsume ∧ t.slot = s.slot := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      rw [← rest]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case inactivity =>
    split at edge
    · rw [processInactivityUpdates_frame edge]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases edge; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case participation =>
    split at edge
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact ⟨congrArg (·.validators) restored, congrArg (·.balances) restored,
        congrArg (·.pendingConsolidations) restored,
        congrArg (·.depositBalanceToConsume) restored, congrArg (·.slot) restored⟩
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  case attestingSetUpdate =>
    split at edge
    · -- The update writes only the core entry balance and the sets.
      rw [processAttestingSetUpdate_eq] at edge
      obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
      obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
      obtain ⟨⟨_, core⟩, coreOk, edge⟩ := bind_ok_iff.mp edge
      obtain ⟨⟨_, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
      obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
      obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
      cases edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals simp at other

/-- A stage of a list that holds none of six stages is none of them.

They are the rewards, the registry, slashings, both pending stages and effective balances. -/
theorem EpochStage.records_other_of_mem {stage : EpochStage} {stages : List EpochStage}
    (outside : ∀ k ∈ stages, k ∉ [.rewards, .registry, .slashings,
      .pendingDeposits, .pendingConsolidations, .effectiveBalances])
    (member : stage ∈ stages) :
    stage ≠ .rewards ∧ stage ≠ .registry ∧ stage ≠ .slashings ∧
      stage ≠ .pendingDeposits ∧ stage ≠ .pendingConsolidations ∧
      stage ≠ .effectiveBalances := by
  have away := outside stage member
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at away
  exact away

/-- A trace of stages other than six keeps five fields.

The six: the rewards, the registry, slashings, both pending stages and effective balances.

The fields are the validators, balances, pending consolidations, deposit carry and slot. -/
theorem EpochTrace.records {stages : List EpochStage} {s t : BeaconState preset fork}
    (outside : ∀ k ∈ stages, k ∉ [.rewards, .registry, .slashings,
      .pendingDeposits, .pendingConsolidations, .effectiveBalances])
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    t.validators = s.validators ∧ t.balances = s.balances ∧
      t.pendingConsolidations = s.pendingConsolidations ∧
      t.depositBalanceToConsume = s.depositBalanceToConsume ∧ t.slot = s.slot :=
  trace.transport (fun (a b : BeaconState preset fork) => b.validators = a.validators ∧
      b.balances = a.balances ∧ b.pendingConsolidations = a.pendingConsolidations ∧
      b.depositBalanceToConsume = a.depositBalanceToConsume ∧ b.slot = a.slot)
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2.1.trans one.2.2.2.1, two.2.2.2.2.trans one.2.2.2.2⟩)
    fun stage member _ _ computed => by
      have away := outside stage member
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at away
      exact (EpochStage.action_cases.mp computed).records away

/-- An epoch stage keeps the validators, with two kinds of exception.

The exceptions are three stages, and from PQ the pending consolidations.

The three are registry updates, pending deposits and effective-balance updates.

From PQ the pending consolidations keep the registry only as `PassRegistry`. -/
theorem EpochStage.Edge.validators_eq {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits ∧ stage ≠ .effectiveBalances ∧
      (.pq ≤ fork → stage ≠ .pendingConsolidations)) :
    t.validators = s.validators := by
  cases stage
  case rewards => rw [processRewardsAndPenalties_frame edge]
  case slashings => rw [processSlashings_frame edge]
  case pendingConsolidations =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact (processPendingConsolidations_kept edge).1.1
        (Nat.lt_of_not_le fun pq => other.2.2.2 pq rfl)
    · exact edge ▸ rfl
  case registry | pendingDeposits | effectiveBalances => simp at other
  all_goals exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).1

/-- A pass over pending consolidations keeps the lifecycle.

From PQ it may raise the effective balance of a target, and it keeps every other field. -/
theorem RegistryLifecycle.of_pass {consolidations : List PendingConsolidation}
    {s t : BeaconState preset fork} (kept : PassRegistry consolidations s t) :
    RegistryLifecycle s t :=
  ⟨Nat.le_of_eq kept.size_eq.symm, fun _ _ found => by
    obtain ⟨w, read, same⟩ := kept.lookup found
    exact ⟨w, read, ⟨fun _ => congrArg (·.activationEpoch) same,
      fun _ => congrArg (·.exitEpoch) same⟩⟩⟩

/-- A step keeps the end of the exit queue and the balance left to consume in it. -/
private def ExitQueueKept (s t : BeaconState preset fork) : Prop :=
  t.earliestExitEpoch = s.earliestExitEpoch ∧ t.exitBalanceToConsume = s.exitBalanceToConsume

private theorem ExitQueueKept.trans {s m t : BeaconState preset fork} (one : ExitQueueKept s m)
    (two : ExitQueueKept m t) : ExitQueueKept s t :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

private theorem exitQueue_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (ok : increaseBalance state index delta = .ok after) : ExitQueueKept state after := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  exact ⟨rfl, rfl⟩

private theorem exitQueue_addValidatorToRegistry {pubkey : BLSPubkey} {credentials : Bytes32}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {amount : Gwei} (added : addValidatorToRegistry state pubkey credentials amount xmssPubkey
      vrfRoot = .ok after) :
    ExitQueueKept state after := by
  unfold addValidatorToRegistry at added
  split at added
  · simp only [addValidatorToRegistryAltair, bind_ok_iff, liftAccessor_ok,
      pure, Except.pure, Except.ok.injEq] at added
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
    exact ⟨rfl, rfl⟩
  · split at added <;> cases added
    exact ⟨rfl, rfl⟩

/-- A pending deposit keeps the exit queue: admission and registration assign no queued exit. -/
private theorem exitQueue_applyPendingDeposit {d : PendingDeposit}
    (run : applyPendingDeposit config checks state d = .ok after) : ExitQueueKept state after :=
  applyPendingDeposit_of ExitQueueKept (fun _ => ⟨rfl, rfl⟩) (fun a b => a.trans b)
    (fun h => exitQueue_increaseBalance h) (fun h => exitQueue_addValidatorToRegistry h)
    -- An exit at once writes the epochs of the new validator directly, with no exit churn.
    (fun _ _ _ _ _ written => by obtain ⟨_, rfl⟩ := setValidator_ok written; exact ⟨rfl, rfl⟩)
    run

/-- Every epoch stage other than the registry updates keeps the end of the exit queue.

It also keeps the balance left to consume in that last exit epoch. -/
theorem EpochStage.Edge.exitQueue {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t) (other : stage ≠ .registry) :
    t.earliestExitEpoch = s.earliestExitEpoch ∧
      t.exitBalanceToConsume = s.exitBalanceToConsume := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case registry => exact absurd rfl other
  case justification => rw [processJustificationAndFinalization_eq edge]; exact ⟨rfl, rfl⟩
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact ⟨rfl, rfl⟩
  case slashings => rw [processSlashings_frame edge]; exact ⟨rfl, rfl⟩
  case effectiveBalances => rw [processEffectiveBalanceUpdates_frame edge]; exact ⟨rfl, rfl⟩
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact ⟨rfl, rfl⟩
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact ⟨rfl, rfl⟩
  case participation =>
    split at edge
    · subst edge
      exact ⟨rfl, rfl⟩
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact ⟨congrArg (·.earliestExitEpoch) restored, congrArg (·.exitBalanceToConsume) restored⟩
  case pendingDeposits =>
    split at edge
    · exact processPendingDeposits_of ExitQueueKept (fun _ => ⟨rfl, rfl⟩)
        (fun one two => one.trans two) (fun step => exitQueue_applyPendingDeposit step)
        (fun _ _ _ => ⟨rfl, rfl⟩) edge
    · subst edge
      exact ⟨rfl, rfl⟩
  case attestingSetUpdate =>
    split at edge
    · rw [processAttestingSetUpdate_eq] at edge
      obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
      obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
      obtain ⟨⟨_, core⟩, coreOk, edge⟩ := bind_ok_iff.mp edge
      obtain ⟨⟨_, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
      obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
      obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
      cases edge
      exact ⟨rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl⟩
  case pendingConsolidations =>
    split at edge
    · exact processPendingConsolidations_exitQueue edge
    · subst edge
      exact ⟨rfl, rfl⟩
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl⟩
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        exact ⟨rfl, rfl⟩
      · cases edge; exact ⟨rfl, rfl⟩
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl⟩
  all_goals
    split at edge
    · first
        | rw [processInactivityUpdates_frame edge]
        | rw [processEth1DataReset_frame edge]
        | rw [processBuilderPendingPayments_eq edge]
        | (simp only [processProposerLookahead, processPtcWindow, bind_ok_iff, pure,
            Except.pure, Except.ok.injEq] at edge
           obtain ⟨_, _, _, _, rfl⟩ := edge)
      exact ⟨rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl⟩

/-! ## Mutators -/

theorem registryLifecycle_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    RegistryLifecycle state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · have same := (exitQueue_validators_removed queue).1
    -- Only a validator with no exit epoch gets one.
    exact (RegistryLifecycle.of_data (by rw [same])).trans <|
      .setValidator ((getValidator_of_validators_eq same index).trans found) set
        ⟨fun _ => rfl, fun set => absurd far set⟩

theorem registryLifecycle_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    RegistryLifecycle state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- The writes after the whistleblower is paid keep the registry.
  have cancelled : after.validators = run.last.validators := by
    rw [done, run.validators_result]
  -- Marking the validator slashed does not change its activation or exit epoch.
  exact (registryLifecycle_initiateValidatorExit run.exitedOk).trans <|
    ((RegistryLifecycle.setValidator run.validatorOk run.markedOk
      ⟨fun _ => rfl, fun _ => rfl⟩).trans (by exact .of_data rfl)).trans <|
    (RegistryLifecycle.decreaseBalance run.loweredOk).trans <|
    (RegistryLifecycle.increaseBalance run.raisedOk).trans <|
    (RegistryLifecycle.increaseBalance run.lastOk).trans (.of_data (by rw [cancelled]))

/-! ## The steps of a block -/

theorem registryLifecycle_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : RegistryLifecycle state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact .of_data rfl

theorem registryLifecycle_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) :
    RegistryLifecycle state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact .of_data rfl

theorem registryLifecycle_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : RegistryLifecycle state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  exact .of_data (by rw [← rest])

theorem registryLifecycle_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    RegistryLifecycle state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact registryLifecycle_slashValidator slashed

theorem registryLifecycle_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    RegistryLifecycle step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (.refl _) fun _ _ slashed =>
    registryLifecycle_slashValidator slashed

theorem registryLifecycle_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    RegistryLifecycle state after :=
  foldlM_slashIfSlashable_rel RegistryLifecycle .refl (fun one two => one.trans two)
    (fun _ _ ok => registryLifecycle_slashValidator ok)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

theorem registryLifecycle_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    RegistryLifecycle state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
    have last : RegistryLifecycle raised after := by
      rw [written]
      exact .of_data rfl
    have flagged : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        RegistryLifecycle state (setEpochParticipation state current participation) := by
      intro current participation
      unfold setEpochParticipation
      split <;> exact .of_data rfl
    exact (flagged _ _).trans ((RegistryLifecycle.increaseBalance raisedOk).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    exact .of_data (by rw [← rest])

/-- Successful admission appends without replacing any existing validator. -/
private theorem registryLifecycle_addValidatorToRegistry {pubkey : BLSPubkey}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount xmssPubkey vrfRoot
      = .ok after) :
    RegistryLifecycle state after :=
  .append (addValidatorToRegistry_validators_eq_push computed)

theorem registryLifecycle_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    RegistryLifecycle state after :=
  applyPendingDeposit_of RegistryLifecycle .refl (fun one two => one.trans two)
    (fun h => .increaseBalance h) (fun h => registryLifecycle_addValidatorToRegistry h)
    -- An exit at once writes a new validator, which had neither an activation nor an exit.
    (fun _ addedOk position read _ written => by
      have found := getValidator_eq_ok_iff.mp read
      rw [addValidatorToRegistry_validators_eq_push addedOk, position,
        Array.getElem?_push_size, Option.some.injEq] at found
      exact .setValidator read written ⟨fun set => absurd (by rw [← found]; rfl) set,
        fun set => absurd (by rw [← found]; rfl) set⟩) computed

private theorem registryLifecycle_applyDeposit {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : BLSSignature}
    (computed :
      applyDeposit config checks state pubkey withdrawalCredentials amount signature = .ok after) :
    RegistryLifecycle state after := by
  rcases applyDeposit_cases computed with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, computed⟩
  · exact .refl _
  · exact .of_data rfl
  · exact (registryLifecycle_addValidatorToRegistry added).trans (.of_data rfl)
  · exact registryLifecycle_applyPendingDeposit computed

theorem registryLifecycle_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    RegistryLifecycle state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  exact (RegistryLifecycle.of_data (state := state)
    (after := { state with eth1DepositIndex := fun _ => next }) rfl).trans
    (registryLifecycle_applyDeposit applied)

theorem registryLifecycle_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    RegistryLifecycle state after :=
  registryLifecycle_initiateValidatorExit (processVoluntaryExit_initiates computed)

/-! ## Requests of the execution layer -/

theorem registryLifecycle_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    RegistryLifecycle state after := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields computed
  exact .of_data rfl

private theorem registryLifecycle_computeExitEpochAndUpdateChurn {electra : .pectra ≤ fork}
    {exitBalance : Gwei} {epoch : Epoch}
    (computed :
      computeExitEpochAndUpdateChurn config state electra exitBalance = .ok (after, epoch)) :
    RegistryLifecycle state after := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
  exact .of_data rfl

private theorem registryLifecycle_computeConsolidationEpochAndUpdateChurn {electra : .pectra ≤ fork}
    {balance : Gwei} {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (after, epoch)) :
    RegistryLifecycle state after := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  exact .of_data rfl

private theorem registryLifecycle_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    RegistryLifecycle state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    exact (registryLifecycle_computeExitEpochAndUpdateChurn churned).trans (.of_data rfl)
  · cases computed
    exact .refl _

/-- A withdrawal request keeps the lifecycle, at every fork. -/
theorem registryLifecycle_processWithdrawalRequest_atFork
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    RegistryLifecycle state after := by
  rcases withdrawalRequest_cases computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact registryLifecycle_initiateValidatorExit exited
  · exact registryLifecycle_requestPartialWithdrawal withdrawn

theorem registryLifecycle_processWithdrawalRequest (_beforePq : fork < .pq)
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    RegistryLifecycle state after :=
  registryLifecycle_processWithdrawalRequest_atFork computed

private theorem registryLifecycle_queueExcessActiveBalance {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    RegistryLifecycle state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes computed
  exact .of_data rfl

/-- A switch to compounding changes only the withdrawal credentials of the validator. -/
theorem registryLifecycle_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    RegistryLifecycle state after := by
  rcases switchToCompoundingValidator_run_or_credentials computed with
      ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
  case inr => exact RegistryLifecycle.setValidator rRead rWrite ⟨fun _ => rfl, fun _ => rfl⟩
  exact (RegistryLifecycle.setValidator run.validatorOk run.switchedOk
    ⟨fun _ => rfl, fun _ => rfl⟩).trans (registryLifecycle_queueExcessActiveBalance run.queuedOk)

/-- The source of a consolidation gets an exit epoch, which it did not have. -/
private theorem registryLifecycle_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    RegistryLifecycle state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  exact (registryLifecycle_computeConsolidationEpochAndUpdateChurn run.churned).trans <|
    (RegistryLifecycle.setValidator (old := source) (by exact getValidator_eq_ok_iff.mpr found)
      run.writtenOk ⟨fun _ => rfl, fun set => absurd far set⟩).trans (.of_data rfl)

theorem registryLifecycle_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    RegistryLifecycle state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact .refl _
  · exact registryLifecycle_switchToCompoundingValidator switched
  · exact registryLifecycle_queueConsolidation accepted.sourceAt accepted.sourceStays queued

/-- From Izar, a sweep threshold request keeps the state or rewrites one validator's maximum.

It changes no key, epoch or flag, so each assigned epoch stays. -/
theorem registryLifecycle_processSetSweepThresholdRequest {izar : .izar ≤ fork}
    {request : SetSweepThresholdRequest}
    (computed : processSetSweepThresholdRequest state izar request = .ok after) :
    RegistryLifecycle state after := by
  rcases processSetSweepThresholdRequest_frame computed with rfl | ⟨position, -, rfl⟩
  · exact .refl _
  · exact RegistryLifecycle.putValidator position.isLt ⟨fun _ => rfl, fun _ => rfl⟩

/-- From Gloas, successful parent payload processing preserves each existing validator's index.

This holds at every fork.

It also preserves any assigned activation and exit epochs of each existing validator.

Only withdrawal, consolidation and, from PQ, voluntary exit requests can change validator records.

An exit request only assigns an exit to a validator without one. -/
theorem registryLifecycle_processParentExecutionPayload_atFork
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    RegistryLifecycle state after :=
  processParentExecutionPayload_step_of RegistryLifecycle .refl (fun one two => one.trans two)
    (fun _ same => .of_data (by rw [same]))
    (fun ok => registryLifecycle_processWithdrawalRequest_atFork ok)
    (fun ok => registryLifecycle_processConsolidationRequest ok)
    (fun ok => by
      rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
      · exact .refl _
      · exact registryLifecycle_initiateValidatorExit exited)
    (fun ok => registryLifecycle_processSetSweepThresholdRequest ok) computed

theorem registryLifecycle_processParentExecutionPayload (beforePq : fork < .pq)
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    RegistryLifecycle state after :=
  -- The premise stays, unused, so that named arguments of old readers still apply.
  have _ := beforePq
  registryLifecycle_processParentExecutionPayload_atFork computed

theorem registryLifecycle_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    RegistryLifecycle state after :=
  processExecutionRequests_step_of RegistryLifecycle .refl (fun one two => one.trans two)
    (fun ok => registryLifecycle_processDepositRequest ok)
    (fun ok => registryLifecycle_processWithdrawalRequest (Nat.lt_trans electra.2 (by decide)) ok)
    (fun ok => registryLifecycle_processConsolidationRequest ok) computed

/-! ## Withdrawals -/

/-- Withdrawals change balances and withdrawal bookkeeping, never the validators. -/
private theorem processWithdrawals_validators {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    after.validators = state.validators := by
  have expected {expected : ExpectedWithdrawals}
      (ok : applyExpectedWithdrawals state capella expected = .ok after) :
      after.validators = state.validators := by
    exact applyExpectedWithdrawals_of (fun a b => b.validators = a.validators)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun step => by rw [applyWithdrawal_eq step]) (fun _ same => same) ok
  exact processWithdrawals_of (fun a b => b.validators = a.validators) rfl (fun _ => expected)
    computed

/-- The execution part of a block keeps the validators, at every fork. -/
theorem processBlockExecution_validators {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    after.validators = state.validators :=
  processBlockExecution_step_of (fun a b => b.validators = a.validators) (fun _ => rfl)
    (fun one two => two.trans one) (fun _ same => same) processWithdrawals_validators computed

/-- Before Gloas, the steps of a block before its operations keep the validators.

From Gloas the payload of the parent runs first, and its requests can start exits. -/
theorem OperationsInput.validators_eq {block : BeaconBlock preset fork}
    {input : BeaconState preset fork} (early : fork < .glamsterdam)
    (started : OperationsInput config checks engine state block input) :
    input.validators = state.validators :=
  started.step_of (fun a b => b.validators = a.validators) (fun _ => rfl)
    (fun one two => two.trans one) (fun gloas _ => absurd gloas (Nat.not_le_of_lt early))
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      rfl)
    (fun _ executed => processBlockExecution_validators executed)
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      rfl)
    (fun _ voted => by
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      rw [← rest])

/-! ## Blocks -/

/-- Every block operation preserves the lifecycle of the registry. -/
theorem registryLifecycleBlockLaws :
    BlockOperationLaws config checks (@RegistryLifecycle preset fork fork) where
  refl := .refl
  trans := fun one two => one.trans two
  proposerSlashing := registryLifecycle_processProposerSlashing
  attesterSlashing := registryLifecycle_processAttesterSlashing
  attestation := registryLifecycle_processAttestation
  deposit := registryLifecycle_processDeposit
  initiateValidatorExit := registryLifecycle_initiateValidatorExit
  setValidatorAt := by
    intro _ _ _ _ _ _ found set _ written
    subst written
    exact .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
  executionRequests := registryLifecycle_processExecutionRequests

/-- A change to an execution address changes only the withdrawal credentials of the validator. -/
theorem registryLifecycle_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    RegistryLifecycle state after :=
  registryLifecycleBlockLaws.toBlockPreRequestLaws.blsChange computed

/-- The operations of a block keep the lifecycle of the registry.

They are its slashings, attestations, deposits, exits, credential changes and requests. -/
theorem registryLifecycle_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    RegistryLifecycle state after :=
  registryLifecycleBlockLaws.processOperations computed

theorem registryLifecycle_processBlock (beforePq : fork < .pq)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    RegistryLifecycle state after :=
  registryLifecycleBlockLaws.processBlock
    (fun started => BlockInputLaws.walk
      { refl := .refl
        trans := fun one two => one.trans two
        parentPayload := registryLifecycle_processParentExecutionPayload beforePq
        header := registryLifecycle_processBlockHeader
        execution := fun ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok))
        randao := registryLifecycle_processRandao
        eth1 := registryLifecycle_processEth1Data } started)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
      exact .of_data rfl) computed

/-! ## Blocks at every fork -/

/-- The registry of a later state, for the validators with an assigned activation.

It is at least as long.

Each existing validator remains at its index.

One with an assigned activation keeps its assigned epochs.

It holds for every block at every fork. -/
structure ActivatedLifecycle {fork' : Base.Fork} (state : BeaconState preset fork)
    (after : BeaconState preset fork') : Prop where
  size_le : state.validators.data.size ≤ after.validators.data.size
  validators : ∀ (index : Nat) (validator : Validator),
    state.validators.data[index]? = some validator →
      ∃ later, after.validators.data[index]? = some later ∧
        (validator.activationEpoch ≠ FAR_FUTURE_EPOCH → ValidatorLifecycle validator later)

namespace ActivatedLifecycle

theorem refl (state : BeaconState preset fork) : ActivatedLifecycle state state :=
  ⟨Nat.le_refl _, fun _ validator found => ⟨validator, found, fun _ => .refl validator⟩⟩

theorem trans {fork' fork'' : Base.Fork} {first : BeaconState preset fork}
    {second : BeaconState preset fork'} {third : BeaconState preset fork''}
    (one : ActivatedLifecycle first second) (two : ActivatedLifecycle second third) :
    ActivatedLifecycle first third where
  size_le := Nat.le_trans one.size_le two.size_le
  validators index validator found := by
    obtain ⟨middle, middleFound, oneStep⟩ := one.validators index validator found
    obtain ⟨later, laterFound, twoStep⟩ := two.validators index middle middleFound
    refine ⟨later, laterFound, fun assigned => ?_⟩
    have kept := oneStep assigned
    exact kept.trans (twoStep (by rw [kept.activationEpoch assigned]; exact assigned))

end ActivatedLifecycle

/-- A lifecycle of the whole registry is one of its validators with an assigned activation. -/
theorem RegistryLifecycle.activated {fork' : Base.Fork} {after : BeaconState preset fork'}
    (life : RegistryLifecycle state after) : ActivatedLifecycle state after :=
  ⟨life.size_le, fun index validator found => by
    obtain ⟨later, laterFound, kept⟩ := life.validators index validator found
    exact ⟨later, laterFound, fun _ => kept⟩⟩

theorem activatedLifecycle_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ActivatedLifecycle state after := by
  rcases withdrawalRequest_cases computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact (registryLifecycle_initiateValidatorExit exited).activated
  · exact (registryLifecycle_requestPartialWithdrawal withdrawn).activated

theorem activatedLifecycle_processVoluntaryExitRequest {pq : .izar ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    ActivatedLifecycle state after := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, exited⟩
  · exact .refl _
  · exact (registryLifecycle_initiateValidatorExit exited).activated

theorem activatedLifecycle_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    ActivatedLifecycle state after :=
  processParentExecutionPayload_step_of ActivatedLifecycle .refl (fun one two => one.trans two)
    (fun _ same => (RegistryLifecycle.of_data (by rw [same])).activated)
    (fun ok => activatedLifecycle_processWithdrawalRequest ok)
    (fun ok => (registryLifecycle_processConsolidationRequest ok).activated)
    (fun ok => activatedLifecycle_processVoluntaryExitRequest ok)
    (fun ok => (registryLifecycle_processSetSweepThresholdRequest ok).activated) computed

/-- A block keeps each validator with an assigned activation, at every fork. -/
theorem activatedLifecycle_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ActivatedLifecycle state after := by
  obtain ⟨_, _, -, -, -, first, middle, last⟩ :=
    processBlock_parts_of ActivatedLifecycle RegistryLifecycle RegistryLifecycle
      (fun started => BlockInputLaws.walk
        { refl := .refl
          trans := fun one two => one.trans two
          parentPayload := activatedLifecycle_processParentExecutionPayload
          header := fun ok => (registryLifecycle_processBlockHeader ok).activated
          execution := fun ok =>
            (RegistryLifecycle.of_data
              (congrArg (·.data) (processBlockExecution_validators ok))).activated
          randao := fun ok => (registryLifecycle_processRandao ok).activated
          eth1 := fun ok => (registryLifecycle_processEth1Data ok).activated } started)
      (fun ok => registryLifecycleBlockLaws.processOperations ok) .refl
      (fun ok => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
        exact .of_data rfl) computed
  exact first.trans (middle.trans last).activated

/-! ## The steps of an epoch -/

/-- Joining the activation queue changes only the eligibility epoch. -/
private theorem validatorLifecycle_queueForActivation {validator queued : Validator}
    (computed : queueForActivation state validator = .ok queued) :
    ValidatorLifecycle validator queued := by
  unfold queueForActivation at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ .refl _

private theorem registryLifecycle_updateRegistryEntry {index : Nat}
    (computed : updateRegistryEntry config state index = .ok after) :
    RegistryLifecycle state after := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, queued, queuedOk, marked, markedOk, computed⟩ := computed
  have set := RegistryLifecycle.setValidatorAt found markedOk
    (validatorLifecycle_queueForActivation queuedOk)
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact set.trans (registryLifecycle_initiateValidatorExit exited)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ set

/-- A validator eligible for activation has no activation epoch yet. -/
theorem activationEpoch_of_isEligibleForActivation {validator : Validator}
    (eligible : isEligibleForActivation state validator = true) :
    validator.activationEpoch = FAR_FUTURE_EPOCH := by
  simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq] at eligible
  exact eligible.2

/-- Activating a validator that has no activation epoch yet. -/
private theorem registryLifecycle_activateValidator {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator)
    (far : validator.activationEpoch = FAR_FUTURE_EPOCH)
    (computed : activateValidator state index = .ok after) : RegistryLifecycle state after := by
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨old, oldFound, _, _, set⟩ := computed
  have same := Except.ok.inj (oldFound.symm.trans found)
  subst same
  exact .setValidator oldFound set ⟨fun set => absurd far set, fun _ => rfl⟩

/-- Each index in the activation queue is that of a validator eligible for activation. -/
theorem mem_activationQueue {index : ValidatorIndex}
    (member : index ∈ activationQueue state) :
    ∃ (position : Nat) (validator : Validator), position.toUInt64 = index ∧
      state.validators.data[position]? = some validator ∧
      isEligibleForActivation state validator = true := by
  simp only [activationQueue_eq, List.mem_map, List.mem_mergeSort] at member
  obtain ⟨⟨eligibleEpoch, queuedIndex⟩, member, equal⟩ := member
  simp only [List.mem_filterMap] at member
  obtain ⟨⟨validator, position⟩, positionOk, selected⟩ := member
  split at selected
  · rename_i eligible
    simp only [Option.some.injEq, Prod.mk.injEq] at selected
    obtain ⟨_, rfl⟩ := selected
    refine ⟨position, validator, equal, ?_, eligible⟩
    simpa only [Array.getElem?_toList] using (List.mem_zipIdx_iff_getElem?.mp positionOk)
  · cases selected

/-- Each index put back into the queue is that of a validator with no activation epoch. -/
theorem preActivation_waiting {f : Fork} {s : BeaconState preset f}
    (indexable : s.RegistryIndexable)
    {index : ValidatorIndex} (member : index ∈ preActivationIndices s) :
    ∃ validator, s.validators.data[index.toNat]? = some validator ∧
      validator.activationEpoch = FAR_FUTURE_EPOCH := by
  simp only [preActivationIndices, List.mem_map, List.mem_mergeSort, List.mem_filter] at member
  obtain ⟨⟨validator, position⟩, ⟨located, waiting⟩, rfl⟩ := member
  have read : s.validators.data[position]? = some validator := by
    simpa using List.mem_zipIdx_iff_getElem?.mp located
  have small : position < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp read).1 indexable
  refine ⟨validator, ?_, by simpa using waiting⟩
  rw [Uint64.toNat_toUInt64 small]
  exact read

/-- The activation queue holds each index at most once, while the registry is below `2^64`. -/
theorem activationQueue_nodup (small : state.validators.data.size < 2 ^ 64) :
    (activationQueue state).Nodup := by
  let entries := state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isEligibleForActivation state validator then
      some (validator.activationEligibilityEpoch, index.toUInt64)
    else none
  -- The positions of the registry increase, and below `2^64` their indices of 64 bits differ.
  have base : state.validators.data.toList.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    have := List.pairwise_lt_range' (s := 0) (n := state.validators.data.toList.length)
    rw [← List.zipIdx_map_snd 0] at this
    exact List.pairwise_map.mp this
  have distinct : entries.Pairwise (fun a b => a.2 ≠ b.2) := by
    apply List.Pairwise.filterMap _ ?_ (List.Pairwise.and_mem.mp base)
    rintro ⟨v, i⟩ ⟨w, j⟩ ⟨mi, mj, lt⟩ a ha b hb
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha hb
    obtain ⟨_, rfl⟩ := ha
    obtain ⟨_, rfl⟩ := hb
    have hi : i < state.validators.data.size := by simpa using (List.mem_zipIdx' mi).1
    have hj : j < state.validators.data.size := by simpa using (List.mem_zipIdx' mj).1
    intro equal
    dsimp only at equal lt
    have equalNat := congrArg UInt64.toNat equal
    rw [Uint64.toNat_toUInt64 (by omega), Uint64.toNat_toUInt64 (by omega)] at equalNat
    omega
  have unique : (entries.map (·.2)).Nodup := List.pairwise_map.mpr distinct
  rw [activationQueue_eq]
  exact ((List.mergeSort_perm entries _).map (·.2)).nodup_iff.mpr unique

private theorem foldActivateValidator_of_predicate
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (P : ValidatorIndex → Validator → Prop)
    (activate : ∀ {s t : BeaconState preset fork} {i : ValidatorIndex} {v : Validator},
      P i v → getValidator s i = .ok v → v.activationEpoch = FAR_FUTURE_EPOCH →
      activateValidator s i = .ok t → R s t) :
    ∀ {indices : List ValidatorIndex} {state after : BeaconState preset fork},
      indices.Nodup →
      (∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator ∧
        validator.activationEpoch = FAR_FUTURE_EPOCH ∧ P index validator) →
      indices.foldlM activateValidator state = .ok after → R state after
  | [], state, after, _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ refl state
  | index :: rest, state, after, unique, eligible, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, tail⟩ := computed
    obtain ⟨validator, found, far, property⟩ := eligible index List.mem_cons_self
    obtain ⟨absent, restUnique⟩ := List.nodup_cons.mp unique
    refine trans (activate property found far first)
      (foldActivateValidator_of_predicate R refl trans P activate restUnique
        (fun other member => ?_) tail)
    -- The other validators of the queue are not touched by this activation.
    have distinct : other ≠ index := fun same => absent (same ▸ member)
    obtain ⟨otherValidator, otherFound, otherFar, otherProperty⟩ :=
      eligible other (List.mem_cons_of_mem _ member)
    simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at first
    obtain ⟨_, _, _, _, set⟩ := first
    exact ⟨otherValidator, (getValidator_setValidator_of_ne set distinct).trans otherFound,
      otherFar, otherProperty⟩

/-- Fold distinct activations through a relation using their initially unassigned validators.

The relation supplies its own activation invariant; the fold retains the untouched tail. -/
private theorem foldActivateValidator_of_unassigned
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (activate : ∀ {s t : BeaconState preset fork} {i : ValidatorIndex} {v : Validator},
      getValidator s i = .ok v → v.activationEpoch = FAR_FUTURE_EPOCH →
      activateValidator s i = .ok t → R s t) :
    ∀ {indices : List ValidatorIndex} {state after : BeaconState preset fork},
      indices.Nodup →
      (∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator ∧
        validator.activationEpoch = FAR_FUTURE_EPOCH) →
      indices.foldlM activateValidator state = .ok after → R state after := by
  intro indices state after unique eligible computed
  apply foldActivateValidator_of_predicate R refl trans (fun _ _ => True)
    (fun _ found far ok => activate found far ok) unique ?_ computed
  intro index member
  obtain ⟨v, found, far⟩ := eligible index member
  exact ⟨v, found, far, trivial⟩

/-- The activation callback can read the original queue record's eligibility epoch. -/
theorem foldActivateValidator_of_queue
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    {indices : List ValidatorIndex} {state after : BeaconState preset fork}
    (activate : ∀ {s t : BeaconState preset fork} {i : ValidatorIndex} {v original : Validator},
      i ∈ indices → getValidator state i = .ok original →
      v.activationEligibilityEpoch = original.activationEligibilityEpoch →
      getValidator s i = .ok v → v.activationEpoch = FAR_FUTURE_EPOCH →
      activateValidator s i = .ok t → R s t)
    (unique : indices.Nodup)
    (eligible : ∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator ∧
      validator.activationEpoch = FAR_FUTURE_EPOCH)
    (computed : indices.foldlM activateValidator state = .ok after) : R state after := by
  let P := fun i (v : Validator) => i ∈ indices ∧ ∃ original,
    getValidator state i = .ok original ∧
      v.activationEligibilityEpoch = original.activationEligibilityEpoch
  apply foldActivateValidator_of_predicate R refl trans P ?_ unique ?_ computed
  · intro s t i v property found far ok
    obtain ⟨member, original, located, epoch⟩ := property
    exact activate member located epoch found far ok
  · intro index member
    obtain ⟨v, found, far⟩ := eligible index member
    exact ⟨v, found, far, member, v, found, rfl⟩

/-- From Electra, one entry of the registry pass keeps the lifecycle, at every fork.

An activation it writes replaces an unassigned activation epoch. -/
private theorem registryLifecycle_updateRegistryEntryElectra {activationEpoch : Epoch}
    {index : Nat} (ok : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    RegistryLifecycle state after := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact registryLifecycle_initiateValidatorExit exited
  split at ok
  · rename_i eligible
    rw [liftAccessor_ok] at ok
    have far := activationEpoch_of_isEligibleForActivation eligible
    exact .setValidatorAt found ok ⟨fun set => absurd far set, fun _ => rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ .refl _

theorem registryLifecycle_processRegistryUpdates (_beforePq : fork < .pq)
    (computed : processRegistryUpdates config state = .ok after) :
    RegistryLifecycle state after := by
  by_cases electra : .pectra ≤ fork
  · exact processRegistryUpdates_invariant_of_electra electra (RegistryLifecycle state)
      (fun _ _ _ _ _ before ok => before.trans (registryLifecycle_updateRegistryEntryElectra ok))
      (.refl state) computed
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
  -- Before Electra the registry is within its limit, far below `2^64`.
  have before : fork < .glamsterdam := Nat.lt_trans (Nat.lt_of_not_le electra) (by decide)
  have small : updated.validators.data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (updated.validators.bound before) (UInt64.toNat_lt _)
  refine (RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_updateRegistryEntry ok)
    updatedOk).trans (foldActivateValidator_of_unassigned RegistryLifecycle RegistryLifecycle.refl
      (fun one two => one.trans two)
      (fun found far ok => registryLifecycle_activateValidator found far ok)
      (List.Nodup.sublist (List.take_sublist _ _) (activationQueue_nodup small))
      (fun index member => ?_) activated)
  obtain ⟨position, validator, equal, found, eligible⟩ :=
    mem_activationQueue (List.mem_of_mem_take member)
  refine ⟨validator, ?_, activationEpoch_of_isEligibleForActivation eligible⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have exact : index.toNat = position := by
    rw [← equal, Uint64.toNat_toUInt64 (by omega)]
  simp [getValidator, exact, found]

/-- An update of effective balances changes only the effective balances. -/
theorem registryLifecycle_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    RegistryLifecycle state after := by
  refine processEffectiveBalanceUpdates_induction (RegistryLifecycle state)
    (fun _ _ _ before ok => before.trans ?_) (.refl state) computed
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, _, _, _, _, set⟩ := ok
  exact .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## The steps of an epoch from Altair -/

theorem registryLifecycle_processPendingDeposits {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    RegistryLifecycle state after :=
  processPendingDeposits_of RegistryLifecycle .refl (fun one two => one.trans two)
    (fun ok => registryLifecycle_applyPendingDeposit ok) (fun _ _ _ => .of_data rfl) computed

/-- Before PQ, every epoch stage preserves assigned activation and exit epochs. -/
theorem EpochStage.Edge.registryLifecycle {k : EpochStage} (beforePq : fork < .pq)
    (edge : EpochStage.Edge config checks k state after) : RegistryLifecycle state after := by
  cases k
  case registry => exact registryLifecycle_processRegistryUpdates beforePq edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processPendingDepositsAtFork_of_before _ _ _ _ beforePq] at edge
      exact registryLifecycle_processPendingDeposits edge
    · exact edge ▸ .refl _
  case effectiveBalances => exact registryLifecycle_processEffectiveBalanceUpdates edge
  all_goals exact .of_data (congrArg (·.data) (edge.validators_eq
    ⟨nofun, nofun, nofun, fun pq => absurd beforePq (Nat.not_lt_of_le pq)⟩))

/-! ## The PQ registry updates

From PQ, as from Electra, an activation is written only from the far future.

From PQ, as from Electra, so is an exit.

So from PQ the registry pass keeps the lifecycle. -/

/-- From PQ, the registry updates keep the assigned epochs of every existing registry entry. -/
theorem registryLifecycle_processRegistryUpdates_of_pq (pq : .pq ≤ fork)
    (computed : processRegistryUpdates config state = .ok after) :
    RegistryLifecycle state after :=
  processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) pq)
    (RegistryLifecycle state)
    (fun _ _ _ _ _ before ok => before.trans (registryLifecycle_updateRegistryEntryElectra ok))
    (.refl state) computed

/-- Every epoch stage keeps the lifecycle, at every fork.

The pending consolidations keep every epoch. -/
theorem EpochStage.Edge.registryLifecycle_atFork {k : EpochStage}
    (edge : EpochStage.Edge config checks k state after) : RegistryLifecycle state after := by
  by_cases beforePq : fork < .pq
  · exact edge.registryLifecycle beforePq
  have pq : .pq ≤ fork := Nat.le_of_not_lt beforePq
  cases k
  case registry => exact registryLifecycle_processRegistryUpdates_of_pq pq edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact registryLifecycle_processPendingDeposits edge
    · exact edge ▸ .refl _
  case effectiveBalances => exact registryLifecycle_processEffectiveBalanceUpdates edge
  case pendingConsolidations =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact RegistryLifecycle.of_pass (processPendingConsolidations_kept edge).1
    · subst edge
      exact .refl _
  all_goals
    exact .of_data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))

/-- Every epoch stage keeps the assigned epochs of each validator with an assigned exit. -/
theorem EpochStage.Edge.finiteExitLifecycle {k : EpochStage}
    (edge : EpochStage.Edge config checks k state after) : FiniteExitLifecycle state after :=
  edge.registryLifecycle_atFork.finiteExit

/-- The epoch step keeps the lifecycle at every fork, stage by stage of the epoch schedule. -/
theorem registryLifecycle_processEpoch_atFork
    (computed : processEpoch config checks state = .ok after) : RegistryLifecycle state after := by
  apply (processEpoch_trace computed).transport RegistryLifecycle .refl (fun a b => a.trans b)
  intro k _ a b ok
  exact (EpochStage.action_cases.mp ok).registryLifecycle_atFork

/-- Before PQ, the epoch step keeps the lifecycle, stage by stage of the epoch schedule. -/
theorem registryLifecycle_processEpoch (beforePq : fork < .pq)
    (computed : processEpoch config checks state = .ok after) : RegistryLifecycle state after := by
  apply (processEpoch_trace computed).transport RegistryLifecycle .refl (fun a b => a.trans b)
  intro k _ a b ok
  exact (EpochStage.action_cases.mp ok).registryLifecycle beforePq

/-! ## Slots, upgrades and chains -/

theorem registryLifecycle_advanceSlot (beforePq : fork < .pq)
    (computed : advanceSlot config checks state = .ok after) :
    RegistryLifecycle state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedKept : RegistryLifecycle state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact .of_data rfl
  have epochedKept : RegistryLifecycle run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact registryLifecycle_processEpoch beforePq epochedOk
    · rw [same]
      exact .refl _
  exact cachedKept.trans (epochedKept.trans (.of_data rfl))

/-- Queueing a validator that is not yet active changes its eligibility and effective balance. -/
private theorem registryLifecycle_queuePreActivation {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) :
    RegistryLifecycle state after := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  have reset := RegistryLifecycle.setValidator (old := validator) (by exact found) set₂
    ⟨fun _ => rfl, fun _ => rfl⟩
  exact RegistryLifecycle.trans (by exact .of_data rfl) (reset.trans (.of_data rfl))

theorem registryLifecycle_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (beforePq : post.val.fork < .izar) :
    RegistryLifecycle pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_data (upgradeToAltair_spec upgraded).1
  · subst computed
    exact .of_data rfl
  · subst computed
    exact .of_data rfl
  · subst computed
    exact .of_data rfl
  · obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queued, compounded⟩ := upgraded
    have compoundedKept := RegistryLifecycle.foldlM (fun _ _ _ ok => by
      unfold queueCompoundingExcess at ok
      split at ok
      · split at ok
        · exact registryLifecycle_queueExcessActiveBalance (liftAccessor_ok.mp ok)
        · cases ok
          exact .refl _
      · cases ok
        exact .refl _) compounded
    have queuedKept := RegistryLifecycle.foldlM
      (fun _ _ _ ok => registryLifecycle_queuePreActivation ok) queued
    exact RegistryLifecycle.trans (by exact .of_data rfl) (queuedKept.trans compoundedKept)
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_data (upgradeToFulu_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_data (upgradeToGloas_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact .of_data (upgradeHezeFields_lists _).1
  · obtain ⟨_, _, rfl⟩ := computed
    exact (Nat.lt_irrefl _ beforePq).elim
  · obtain ⟨_, _, rfl⟩ := computed
    exact (Nat.lt_irrefl _ (Nat.lt_trans (by decide : Fork.izar < .pq) beforePq)).elim

/-- Every step of a chain that ends before Izar keeps the lifecycle of the validators. -/
theorem RegistryLifecycle.chainStep {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) (beforePq : last.fork < .izar) :
    RegistryLifecycle first.state last.state := by
  have firstBefore := Nat.lt_of_le_of_lt step.fork_le beforePq
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have rest := processUpgrades_induction
      (property := fun post => post.fork < .izar → RegistryLifecycle advanced post.state)
      (fun {pre post} before ok late =>
        (before (Nat.lt_trans post.2 late)).trans (registryLifecycle_upgradeNext ok late))
      (fun _ => .refl advanced) upgrades beforePq
    exact (registryLifecycle_advanceSlot
      (Nat.lt_trans firstBefore (by decide : Fork.izar < .pq)) slotOk).trans rest
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact registryLifecycle_processBlock (Nat.lt_trans beforePq (by decide : Fork.izar < .pq))
      blockRun.processedOk

/-- A run that ends before Izar preserves the assigned epochs of every existing registry entry. -/
theorem Run.registryLifecycle {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (beforePq : last.fork < .izar) :
    RegistryLifecycle first.state last.state := by
  -- Each chain step preserves assigned epochs.
  --
  -- Composition gives the same result for a run.
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    have middle := Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq
    exact (ih middle).trans (RegistryLifecycle.chainStep step.chainStep beforePq)

/-! ## Runs from Izar

The upgrade to PQ caps every unregistered validator's exit at its epoch.

That includes an exit of `FAR_FUTURE_EPOCH`.

It keeps every activation.

A run that starts at PQ never meets it, and each of its steps keeps the lifecycle. -/

/-- From Izar, an exit request keeps the state or starts an ordinary exit. -/
private theorem registryLifecycle_processVoluntaryExitRequest {pq : .izar ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    RegistryLifecycle state after := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, exited⟩
  · exact .refl _
  · exact registryLifecycle_initiateValidatorExit exited

/-- A block keeps the lifecycle, at every fork. -/
theorem registryLifecycle_processBlock_atFork {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    RegistryLifecycle state after :=
  registryLifecycleBlockLaws.processBlock
    (fun started => BlockInputLaws.walk
      { refl := .refl
        trans := fun one two => one.trans two
        parentPayload := fun computed =>
          processParentExecutionPayload_step_of RegistryLifecycle .refl
            (fun one two => one.trans two) (fun _ same => .of_data (by rw [same]))
            (fun ok => registryLifecycle_processWithdrawalRequest_atFork ok)
            (fun ok => registryLifecycle_processConsolidationRequest ok)
            (fun ok => registryLifecycle_processVoluntaryExitRequest ok)
            (fun ok => registryLifecycle_processSetSweepThresholdRequest ok) computed
        header := registryLifecycle_processBlockHeader
        execution := fun ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok))
        randao := registryLifecycle_processRandao
        eth1 := registryLifecycle_processEth1Data } started)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
      exact .of_data rfl) computed

/-- A slot keeps the lifecycle, at every fork. -/
theorem registryLifecycle_advanceSlot_atFork
    (computed : advanceSlot config checks state = .ok after) :
    RegistryLifecycle state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedKept : RegistryLifecycle state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact .of_data rfl
  have epochedKept : RegistryLifecycle run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · apply (processEpoch_trace epochedOk).transport RegistryLifecycle .refl
        (fun a b => a.trans b)
      intro k _ a b ok
      exact (EpochStage.action_cases.mp ok).registryLifecycle_atFork
    · rw [same]
      exact .refl _
  exact cachedKept.trans (epochedKept.trans (.of_data rfl))

/-- From Izar, every step of a chain keeps the lifecycle of the validators.

The upgrade to PQ carries the registry. -/
theorem RegistryLifecycle.chainStep_of_pq {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) (pq : .izar ≤ first.fork) :
    RegistryLifecycle first.state last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have kept := processUpgrades_induction (forked := ⟨first.fork, advanced⟩)
      (property := fun upgraded => .izar ≤ upgraded.fork ∧
        upgraded.state.validators.data = advanced.validators.data)
      (fun {pre post} ⟨late, same⟩ stepOk =>
        ⟨Nat.le_trans late (Nat.le_of_lt post.2),
          (upgradeNext_validators_of_izar_le stepOk late).trans same⟩) ⟨pq, rfl⟩ upgrades
    exact (registryLifecycle_advanceSlot_atFork slotOk).trans (.of_data kept.2)
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact registryLifecycle_processBlock_atFork blockRun.processedOk

/-- A run that starts at Izar preserves the assigned epochs of every existing registry entry. -/
theorem Run.registryLifecycle_of_pq {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (pq : .izar ≤ first.fork) :
    RegistryLifecycle first.state last.state := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    have middle := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    exact ih.trans (RegistryLifecycle.chainStep_of_pq step.chainStep middle)

/-! ## Runs across the upgrade to PQ

The upgrade to PQ lowers an unregistered validator's assigned exit after its epoch to that epoch.

`upgradePqValidator_lowers_exit` shows this.

The upgrade keeps every activation.

Every other step keeps each assigned epoch.

So across any run each assigned epoch is kept, or lowered to the Izar fork epoch from after it. -/

/-- One validator, later in its life, where an assigned epoch after a bound may be lowered to it. -/
structure ValidatorLifecycleTo (bound : Epoch) (validator later : Validator) : Prop where
  activationEpoch : validator.activationEpoch ≠ FAR_FUTURE_EPOCH →
    later.activationEpoch = validator.activationEpoch ∨
      (bound < validator.activationEpoch ∧ later.activationEpoch = bound)
  exitEpoch : validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
    later.exitEpoch = validator.exitEpoch ∨
      (bound < validator.exitEpoch ∧ later.exitEpoch = bound)

/-- An epoch that a lowering to a bound may have written: kept, or lowered from after the bound. -/
private theorem lowered_trans {bound a b c : Epoch} (far : a ≠ FAR_FUTURE_EPOCH)
    (one : b = a ∨ (bound < a ∧ b = bound))
    (two : b ≠ FAR_FUTURE_EPOCH → c = b ∨ (bound < b ∧ c = bound)) :
    c = a ∨ (bound < a ∧ c = bound) := by
  rcases one with rfl | ⟨late, lowered⟩
  · exact two far
  · -- The bound is below an assigned epoch, so it is not the far future.
    have notFar : bound ≠ FAR_FUTURE_EPOCH := fun same => by
      have := UInt64.lt_iff_toNat_lt.mp late
      have bounded := a.toNat_lt
      rw [same] at this
      change (2 ^ 64 - 1 : Nat) < a.toNat at this
      omega
    rcases two (lowered ▸ notFar) with kept | ⟨again, -⟩
    · exact .inr ⟨late, kept.trans lowered⟩
    · exact absurd (lowered ▸ again) (UInt64.lt_irrefl _)

/-- A lifecycle to a bound keeps an assigned activation epoch assigned.

The bound that may replace it is below an assigned epoch, so it is not the far future. -/
theorem ValidatorLifecycleTo.activated {bound : Epoch} {validator later : Validator}
    (life : ValidatorLifecycleTo bound validator later)
    (activated : validator.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    later.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  rcases life.activationEpoch activated with kept | ⟨late, lowered⟩
  · rwa [kept]
  · intro same
    have := UInt64.lt_iff_toNat_lt.mp late
    have bounded := validator.activationEpoch.toNat_lt
    rw [← lowered, same] at this
    change (2 ^ 64 - 1 : Nat) < _ at this
    omega

theorem ValidatorLifecycleTo.trans {bound : Epoch} {first second third : Validator}
    (one : ValidatorLifecycleTo bound first second)
    (two : ValidatorLifecycleTo bound second third) : ValidatorLifecycleTo bound first third where
  activationEpoch set := lowered_trans set (one.activationEpoch set) two.activationEpoch
  exitEpoch set := lowered_trans set (one.exitEpoch set) two.exitEpoch

theorem ValidatorLifecycle.lifecycleTo {validator later : Validator}
    (life : ValidatorLifecycle validator later) (bound : Epoch) :
    ValidatorLifecycleTo bound validator later :=
  ⟨fun set => .inl (life.activationEpoch set), fun set => .inl (life.exitEpoch set)⟩

/-- An assigned activation never rises. -/
theorem ValidatorLifecycleTo.activation_le {bound : Epoch} {validator later : Validator}
    (life : ValidatorLifecycleTo bound validator later)
    (assigned : validator.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    later.activationEpoch ≤ validator.activationEpoch := by
  rcases life.activationEpoch assigned with same | ⟨late, lowered⟩
  · exact same ▸ UInt64.le_refl _
  · exact lowered ▸ UInt64.le_of_lt late

/-- An assigned exit never rises. -/
theorem ValidatorLifecycleTo.exit_le {bound : Epoch} {validator later : Validator}
    (life : ValidatorLifecycleTo bound validator later)
    (assigned : validator.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    later.exitEpoch ≤ validator.exitEpoch := by
  rcases life.exitEpoch assigned with same | ⟨late, lowered⟩
  · exact same ▸ UInt64.le_refl _
  · exact lowered ▸ UInt64.le_of_lt late

/-- An assigned activation at or below the bound is kept exactly. -/
theorem ValidatorLifecycleTo.activation_of_le {bound : Epoch} {validator later : Validator}
    (life : ValidatorLifecycleTo bound validator later)
    (assigned : validator.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (low : validator.activationEpoch ≤ bound) :
    later.activationEpoch = validator.activationEpoch :=
  (life.activationEpoch assigned).resolve_right fun ⟨late, _⟩ =>
    UInt64.not_le.mpr late low

/-- An assigned exit at or below the bound is kept exactly. -/
theorem ValidatorLifecycleTo.exit_of_le {bound : Epoch} {validator later : Validator}
    (life : ValidatorLifecycleTo bound validator later)
    (assigned : validator.exitEpoch ≠ FAR_FUTURE_EPOCH) (low : validator.exitEpoch ≤ bound) :
    later.exitEpoch = validator.exitEpoch :=
  (life.exitEpoch assigned).resolve_right fun ⟨late, _⟩ => UInt64.not_le.mpr late low

/-- The registry of a later state, where an assigned epoch after a bound may be lowered to it.

It is at least as long, and each existing validator remains at its index. -/
structure RegistryLifecycleTo {fork' : Base.Fork} (bound : Epoch) (state : BeaconState preset fork)
    (after : BeaconState preset fork') : Prop where
  size_le : state.validators.data.size ≤ after.validators.data.size
  validators : ∀ (index : Nat) (validator : Validator),
    state.validators.data[index]? = some validator →
      ∃ later, after.validators.data[index]? = some later ∧
        ValidatorLifecycleTo bound validator later

theorem RegistryLifecycleTo.trans {fork' fork'' : Base.Fork} {bound : Epoch}
    {first : BeaconState preset fork} {second : BeaconState preset fork'}
    {third : BeaconState preset fork''} (one : RegistryLifecycleTo bound first second)
    (two : RegistryLifecycleTo bound second third) : RegistryLifecycleTo bound first third where
  size_le := Nat.le_trans one.size_le two.size_le
  validators index validator found := by
    obtain ⟨middle, middleFound, oneStep⟩ := one.validators index validator found
    obtain ⟨later, laterFound, twoStep⟩ := two.validators index middle middleFound
    exact ⟨later, laterFound, oneStep.trans twoStep⟩

theorem RegistryLifecycle.lifecycleTo {fork' : Base.Fork} {after : BeaconState preset fork'}
    (life : RegistryLifecycle state after) (bound : Epoch) :
    RegistryLifecycleTo bound state after :=
  ⟨life.size_le, fun index validator found => by
    obtain ⟨later, laterFound, step⟩ := life.validators index validator found
    exact ⟨later, laterFound, step.lifecycleTo bound⟩⟩

/-- The earlier of an epoch and a bound is the epoch, or the bound from after it. -/
private theorem min_lowered (a bound : Epoch) :
    min a bound = a ∨ (bound < a ∧ min a bound = bound) := by
  rw [UInt64.min_def]
  split
  · exact .inl rfl
  · rename_i high
    exact .inr ⟨UInt64.not_le.mp high, rfl⟩

/-- Control: the upgrade to PQ lowers an unregistered validator's assigned exit after its epoch.

It lowers it to that epoch. -/
theorem upgradePqValidator_lowers_exit {v w : Validator} {epoch delay : Epoch}
    (ok : upgradePqValidator epoch delay false v = .ok w)
    (late : epoch < v.exitEpoch) :
    w.exitEpoch = epoch ∧ w.exitEpoch ≠ v.exitEpoch := by
  rw [upgradePqValidator_eq ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have low : min v.exitEpoch epoch = epoch := by
    rw [UInt64.min_def]; split
    · rename_i le; exact absurd le (UInt64.not_le.mpr late)
    · rfl
  exact ⟨low, fun same => by rw [low] at same; exact (UInt64.lt_irrefl _) (same ▸ late)⟩

/-- The upgrade of one validator to PQ lowers an assigned epoch after its epoch to it.

It keeps every activation, and lowers only the exit of an unregistered validator. -/
theorem upgradePqValidator_lifecycleTo {v w : Validator} {epoch delay : Epoch}
    {registered : Bool} (ok : upgradePqValidator epoch delay registered v = .ok w) :
    ValidatorLifecycleTo epoch v w := by
  rw [upgradePqValidator_eq ok]
  split
  · exact ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩
  · exact ⟨fun _ => .inl rfl, fun _ => min_lowered _ _⟩

/-- The upgrade to Izar lowers an assigned epoch after the epoch of its Heze state to that epoch.

Each registered validator must have no exit.

Before pq-orbit dcf80de99 the merge overwrote a source's exit with the current epoch. -/
theorem registryLifecycleTo_upgradeToIzar {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    RegistryLifecycleTo (getCurrentEpoch pre) pre post := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToIzar_merged ok
  obtain ⟨size, roles⟩ := computeValidators_spec (upgradeToIzar_validators ok merge)
  have positions := removeUnfinalizedPqRegistrations_positions merge
  refine ⟨Nat.le_of_eq (size.trans positions.1).symm, fun i v found => ?_⟩
  obtain ⟨x, xFound, keep⟩ := positions.2.2 i v found
  obtain ⟨x', xFound', exits⟩ := removeUnfinalizedPqRegistrations_exits merge i v found
  obtain rfl := Option.some.inj (xFound'.symm.trans xFound)
  obtain ⟨inMerged, rfl⟩ := Array.getElem?_eq_some_iff.mp xFound
  have outside : i < post.validators.data.size := size ▸ inMerged
  refine ⟨post.validators.data[i], Array.getElem?_eq_getElem outside, ?_⟩
  -- The filter keeps each activation, and each assigned exit.
  have merged : ValidatorLifecycleTo (getCurrentEpoch pre) v merged.validators.data[i] :=
    ⟨fun _ => .inl keep.2.2.1, fun assigned => by
      rcases exits with ⟨exit, -⟩ | ⟨far, -, -⟩
      · exact .inl exit
      · exact absurd far assigned⟩
  obtain ⟨w, role, eq⟩ := roles i inMerged outside
  rw [removeUnfinalizedPqRegistrations_epoch merge] at role
  -- Placing the keys keeps every epoch.
  have keys : ValidatorLifecycleTo (getCurrentEpoch pre) w post.validators.data[i] :=
    ⟨fun _ => .inl (by rw [eq, upgradePqKeys_activationEpoch]),
      fun _ => .inl (by rw [eq, upgradePqKeys_exitEpoch])⟩
  exact (merged.trans (upgradePqValidator_lifecycleTo role)).trans keys

/-- A chain step keeps the registered validators of Heze unexited, once it starts with them so. -/
theorem ChainStep.registeredEligible {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last)
    (registered : ∀ (heze : .hegota ≤ first.fork) (before : first.fork < .izar),
      RegisteredValidatorsEligible first.state ⟨heze, before⟩) :
    ∀ (heze : .hegota ≤ last.fork) (before : last.fork < .izar),
      RegisteredValidatorsEligible last.state ⟨heze, before⟩ := by
  intro late before
  have middle := Nat.lt_of_le_of_lt step.fork_le before
  cases step with
  | slot ok =>
    obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction (forked := ⟨_, advanced⟩) (property := fun z =>
      ∀ (h : .hegota ≤ z.fork) (before : z.fork < .izar), RegisteredValidatorsEligible z.state ⟨h,
        before⟩)
      (fun {_ post} held step h early => upgradeNext_registeredEligible step held h early)
      (fun h _ => advanceSlot_registeredEligible slot (registered h middle)) upgrades
      late before
  | block _ _ _ ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact processBlock_registeredEligible blockRun.processedOk (registered late middle)

/-- Take a step of a chain and an assigned epoch.

The step keeps the epoch, or lowers it to the Izar fork epoch from after it.

Only the upgrade to Izar lowers one, and it is due at the Izar fork epoch.

The upgrade to PQ carries the registry. -/
theorem RegistryLifecycleTo.chainStep {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) :
    RegistryLifecycleTo config.IZAR_FORK_EPOCH first.state last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have rest := processUpgrades_induction_due (forked := ⟨first.fork, advanced⟩)
      (property := fun post => RegistryLifecycleTo config.IZAR_FORK_EPOCH advanced post.state)
      (fun {pre post} due before stepOk => by
        by_cases late : .izar ≤ post.val.fork
        · by_cases started : .izar ≤ pre.fork
          · -- From Izar the upgrade to PQ carries the registry.
            exact before.trans ((RegistryLifecycle.of_data
              (upgradeNext_validators_of_izar_le stepOk started)).lifecycleTo _)
          have izar := upgradeNext_eq_izar_of_crossing stepOk (Nat.lt_of_not_le started) late
          obtain ⟨heze, upgraded, rfl, reached, upgradeOk⟩ := upgradeNext_toIzar stepOk izar
          have epoch := upgradeDue_izar_epoch due
          rw [reached]
          have lowered := registryLifecycleTo_upgradeToIzar upgradeOk
          rw [epoch] at lowered
          exact before.trans ⟨lowered.size_le, lowered.validators⟩
        · exact before.trans
            ((registryLifecycle_upgradeNext stepOk (Nat.lt_of_not_le late)).lifecycleTo _))
      ((RegistryLifecycle.refl advanced).lifecycleTo _) upgrades
    exact (registryLifecycle_advanceSlot_atFork slotOk).lifecycleTo _ |>.trans rest
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact (registryLifecycle_processBlock_atFork blockRun.processedOk).lifecycleTo _

/-- Across any run, each assigned epoch is kept, or lowered to the Izar fork epoch from after it.

So an assigned epoch at or below the Izar fork epoch is kept exactly.

Suppose `config.IZAR_FORK_EPOCH = FAR_FUTURE_EPOCH`.

Then every assigned activation and exit epoch is kept exactly. -/
theorem Run.registryLifecycleTo {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    RegistryLifecycleTo config.IZAR_FORK_EPOCH first.state last.state := by
  induction run with
  | nil => exact (RegistryLifecycle.refl _).lifecycleTo _
  | snoc pre step ih => exact ih.trans (RegistryLifecycleTo.chainStep step.chainStep)

/-- Each validator of the first state is still at its index, and keeps an assigned activation. -/
structure RegistryActivationsKept {fork' : Base.Fork} (state : BeaconState preset fork)
    (after : BeaconState preset fork') : Prop where
  validators : ∀ (index : Nat) (validator : Validator),
    state.validators.data[index]? = some validator →
      ∃ later, after.validators.data[index]? = some later ∧
        (validator.activationEpoch ≠ FAR_FUTURE_EPOCH →
          later.activationEpoch = validator.activationEpoch)

theorem RegistryActivationsKept.trans {fork' fork'' : Base.Fork}
    {first : BeaconState preset fork} {second : BeaconState preset fork'}
    {third : BeaconState preset fork''} (one : RegistryActivationsKept first second)
    (two : RegistryActivationsKept second third) : RegistryActivationsKept first third where
  validators index validator found := by
    obtain ⟨middle, middleFound, oneKept⟩ := one.validators index validator found
    obtain ⟨later, laterFound, twoKept⟩ := two.validators index middle middleFound
    exact ⟨later, laterFound, fun assigned =>
      (twoKept (oneKept assigned ▸ assigned)).trans (oneKept assigned)⟩

theorem RegistryLifecycle.activationsKept {fork' : Base.Fork} {after : BeaconState preset fork'}
    (life : RegistryLifecycle state after) : RegistryActivationsKept state after :=
  ⟨fun index validator found => by
    obtain ⟨later, laterFound, step⟩ := life.validators index validator found
    exact ⟨later, laterFound, step.activationEpoch⟩⟩

/-- The upgrade to Izar keeps every activation epoch: it lowers only exits. -/
theorem upgradeToIzar_activationsKept {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    RegistryActivationsKept pre post := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToIzar_merged ok
  obtain ⟨size, roles⟩ := computeValidators_spec (upgradeToIzar_validators ok merge)
  have positions := removeUnfinalizedPqRegistrations_positions merge
  refine ⟨fun i v found => ?_⟩
  obtain ⟨x, xFound, keep⟩ := positions.2.2 i v found
  obtain ⟨inMerged, rfl⟩ := Array.getElem?_eq_some_iff.mp xFound
  have outside : i < post.validators.data.size := size ▸ inMerged
  refine ⟨post.validators.data[i], Array.getElem?_eq_getElem outside, fun _ => ?_⟩
  obtain ⟨w, role, eq⟩ := roles i inMerged outside
  rw [eq, upgradePqKeys_activationEpoch, upgradePqValidator_activationEpoch role]
  exact keep.2.2.1

/-- A chain step keeps every assigned activation epoch. -/
theorem RegistryActivationsKept.chainStep {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) :
    RegistryActivationsKept first.state last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have rest := processUpgrades_induction_due (forked := ⟨first.fork, advanced⟩)
      (property := fun post => RegistryActivationsKept advanced post.state)
      (fun {pre post} _ before stepOk => by
        by_cases late : .izar ≤ post.val.fork
        · by_cases started : .izar ≤ pre.fork
          · exact before.trans (RegistryLifecycle.of_data
              (upgradeNext_validators_of_izar_le stepOk started)).activationsKept
          have izar := upgradeNext_eq_izar_of_crossing stepOk (Nat.lt_of_not_le started) late
          obtain ⟨heze, upgraded, rfl, reached, upgradeOk⟩ := upgradeNext_toIzar stepOk izar
          rw [reached]
          have kept := upgradeToIzar_activationsKept upgradeOk
          exact before.trans ⟨kept.validators⟩
        · exact before.trans
            (registryLifecycle_upgradeNext stepOk (Nat.lt_of_not_le late)).activationsKept)
      (RegistryLifecycle.refl advanced).activationsKept upgrades
    exact (registryLifecycle_advanceSlot_atFork slotOk).activationsKept.trans rest
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact (registryLifecycle_processBlock_atFork blockRun.processedOk).activationsKept

/-- Across any run, each assigned activation epoch is kept exactly.

With `Run.registryLifecycleTo`, an assigned exit epoch never rises. -/
theorem Run.registryActivationsKept {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    RegistryActivationsKept first.state last.state := by
  induction run with
  | nil => exact (RegistryLifecycle.refl _).activationsKept
  | snoc pre step ih => exact ih.trans (RegistryActivationsKept.chainStep step.chainStep)

/-- A lifecycle up to a bound is the exact one for epochs at or below the bound. -/
theorem ValidatorLifecycleTo.toLifecycle {bound : Epoch} {validator later : Validator}
    (life : ValidatorLifecycleTo bound validator later)
    (activationLow : validator.activationEpoch ≠ FAR_FUTURE_EPOCH →
      validator.activationEpoch ≤ bound)
    (exitLow : validator.exitEpoch ≠ FAR_FUTURE_EPOCH → validator.exitEpoch ≤ bound) :
    ValidatorLifecycle validator later :=
  ⟨fun set => life.activation_of_le set (activationLow set),
    fun set => life.exit_of_le set (exitLow set)⟩

/-- A run that ends before Izar meets no upgrade to PQ, so it keeps each assigned epoch exactly. -/
theorem Run.registryLifecycleTo_of_lt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (beforePq : last.fork < .izar) :
    RegistryLifecycle first.state last.state :=
  run.registryLifecycle beforePq

/-! ## Admissions within one step -/

/-- A validator with neither an activation epoch nor an exit epoch assigned.

Keeping both unassigned lets activity checks exclude a later exit request. -/
def Unassigned (v : Validator) : Prop :=
  v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH

/-- Every validator at position `n` or later is unassigned. -/
def UnassignedFrom (n : Nat) {fork : Fork} (s : BeaconState preset fork) : Prop :=
  ∀ i v, n ≤ i → s.validators.data[i]? = some v → Unassigned v

/-- No validator lies past the end of the registry, so the registry size is unassigned from. -/
theorem unassignedFrom_size (s : BeaconState preset fork) :
    UnassignedFrom s.validators.data.size s := by
  intro i v large found
  have := (Array.getElem?_eq_some_iff.mp found).1
  omega

/-- Each position from which the earlier registry is unassigned stays so in the later one. -/
def UnassignedKept {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ n, UnassignedFrom n s → UnassignedFrom n t

namespace UnassignedKept

private theorem refl (s : BeaconState preset fork) : UnassignedKept s s := fun _ => id

private theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : UnassignedKept s t) (two : UnassignedKept t u) :
    UnassignedKept s u := fun n => two n ∘ one n

private theorem of_data {g : Fork} {t : BeaconState preset g}
    (same : t.validators.data = state.validators.data := by rfl) : UnassignedKept state t := by
  intro n h i v hi found
  exact h i v hi (same ▸ found)

private theorem setValidatorAt {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old)
    (set : state.setValidatorAt i v = .ok after)
    (keeps : Unassigned old → Unassigned v) : UnassignedKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  intro n h j w large read
  simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set] at read
  split at read
  · rename_i same
    subst j
    cases read
    apply keeps (h i old large ?_)
    simp [Array.getElem?_eq_getElem inside, oldEq]
  · exact h j w large read

private theorem setValidator {i : ValidatorIndex} {old v : Validator}
    (found : getValidator state i = .ok old)
    (set : state.setValidator i v = .ok after)
    (keeps : Unassigned old → Unassigned v) : UnassignedKept state after :=
  setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) keeps

private theorem append {v : Validator}
    (added : after.validators.data = state.validators.data.push v)
    (pending : Unassigned v) : UnassignedKept state after := by
  intro n h i w large found
  rw [added, Array.getElem?_push] at found
  split at found
  · cases found; exact pending
  · exact h i w large found

private theorem increaseBalance {i : ValidatorIndex} {amount : Gwei}
    (ok : Consensus.increaseBalance state i amount = .ok after) : UnassignedKept state after :=
  of_data (congrArg (·.data) (increaseBalance_validators ok))

/-- Before PQ, a pending deposit appends only an unassigned validator.

From Izar the new validator of a legacy deposit exits at once, so it is assigned an exit. -/
private theorem applyPendingDeposit {deposit : PendingDeposit} (before : fork < .izar)
    (ok : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    UnassignedKept state after := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
  rotate_right
  · exact absurd pq (Nat.not_le_of_lt before)
  · exact refl _
  · exact increaseBalance raised
  · exact append (addValidatorToRegistry_validators_eq_push added) ⟨rfl, rfl⟩

private theorem applyDeposit {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : BLSSignature} (before : fork < .hegota)
    (ok : Consensus.applyDeposit config checks state pubkey credentials amount signature =
      .ok after) : UnassignedKept state after := by
  rcases applyDeposit_cases ok with rfl | ⟨_, middle, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact refl _
  · exact of_data
  · exact (append (addValidatorToRegistry_validators_eq_push added) ⟨rfl, rfl⟩).trans
      (of_data (state := middle))
  · exact applyPendingDeposit (Nat.lt_trans before (by decide)) ok

theorem processDeposit {before : fork < .hegota} {deposit : Deposit}
    (ok : Consensus.processDeposit config checks before state deposit = .ok after) :
    UnassignedKept state after := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact (of_data (state := state)
    (t := { state with eth1DepositIndex := fun _ => next })).trans (applyDeposit before credited)

private theorem inactive {v : Validator} (pending : Unassigned v) (e : Epoch) :
    isActiveValidator v e = false := by
  simp only [isActiveValidator, pending.1, pending.2, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  by_cases h : FAR_FUTURE_EPOCH ≤ e
  · exact Or.inr (UInt64.not_lt.mpr h)
  · exact Or.inl h

private theorem initiateValidatorExit {i : ValidatorIndex} {v : Validator}
    (found : getValidator state i = .ok v) (notPending : ¬Unassigned v)
    (ok : Consensus.initiateValidatorExit config state i = .ok after) :
    UnassignedKept state after := by
  obtain ⟨old, read, unchanged | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]; exact refl _
  · have equal := Except.ok.inj (read.symm.trans found)
    have same := (exitQueue_validators_removed queue).1
    exact (of_data (congrArg (·.data) same)).trans <|
      setValidator ((getValidator_of_validators_eq same i).trans read) set
        (fun h => False.elim (notPending (equal ▸ h)))

private theorem processVoluntaryExit {signed : SignedVoluntaryExit}
    (ok : Consensus.processVoluntaryExit config checks state signed = .ok after) :
    UnassignedKept state after := by
  obtain ⟨_, found, active, _⟩ := processVoluntaryExit_checks ok
  exact initiateValidatorExit found
    (fun pending => Bool.false_ne_true ((inactive pending _).symm.trans active))
    (processVoluntaryExit_initiates ok)

private theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : Consensus.processBlsToExecutionChange config checks state signed = .ok after) :
    UnassignedKept state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have set := run.nextOk
  apply setValidator found set
  rintro ⟨activation, exit⟩
  exact ⟨activation, exit⟩

private theorem queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.queueExcessActiveBalance state electra index = .ok after) :
    UnassignedKept state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact of_data

private theorem switchToCompoundingValidator {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.switchToCompoundingValidator state electra index = .ok after) :
    UnassignedKept state after := by
  rcases switchToCompoundingValidator_run_or_credentials ok with
      ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
  case inr => exact setValidator rRead rWrite (fun h => h)
  exact (setValidator run.validatorOk run.switchedOk (fun h => h)).trans
    (queueExcessActiveBalance run.queuedOk)

private theorem requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (ok : Consensus.requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) : UnassignedKept state after := by
  simp only [Consensus.requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure,
    Except.pure] at ok
  obtain ⟨_, _, _, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := ok
    have same := (computeExitEpochAndUpdateChurn_earliest churned).2.1
    exact (of_data (by rw [same])).trans of_data
  · cases ok; exact refl _

/-- A validator that may make a request is active. -/
private theorem isActiveValidator_of_canRequest {v : Validator}
    (allowed : canRequest config state v = .ok true) :
    isActiveValidator v (getCurrentEpoch state) = true := by
  unfold canRequest at allowed
  dsimp only at allowed
  split at allowed
  · cases allowed
  · rename_i guard
    cases h : isActiveValidator v (getCurrentEpoch state) <;> simp_all

private theorem processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (ok : Consensus.processWithdrawalRequest config state electra request = .ok after) :
    UnassignedKept state after := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, accepted, exited⟩ |
    ⟨_, _, _, _, withdrawn⟩
  · exact refl _
  · exact initiateValidatorExit (config := config) (getValidator_eq_ok_iff.mpr accepted.found)
      (fun pending => Bool.false_ne_true ((inactive pending _).symm.trans
        (isActiveValidator_of_canRequest accepted.allowed))) exited
  · exact requestPartialWithdrawal withdrawn

private theorem queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (notPending : ¬Unassigned source)
    (ok : Consensus.queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) : UnassignedKept state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  exact (of_data rfl).trans <| (setValidator (by exact getValidator_eq_ok_iff.mpr found)
    run.writtenOk (fun h => False.elim (notPending h))).trans of_data

private theorem processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : Consensus.processConsolidationRequest config state electra request = .ok after) :
    UnassignedKept state after := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact refl _
  · exact switchToCompoundingValidator switched
  · exact queueConsolidation accepted.sourceAt
      (fun pending => Bool.false_ne_true ((inactive pending _).symm.trans
        accepted.sourceActiveAtFork))
      queued

private theorem processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : Consensus.processDepositRequest state electra request = .ok after) :
    UnassignedKept state after :=
  of_data (congrArg (·.data) (processDepositRequest_registry_balances ok).1)

private theorem processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : Consensus.processExecutionRequests config state body electra = .ok after) :
    UnassignedKept state after :=
  processExecutionRequests_step_of UnassignedKept refl (fun one two => one.trans two)
    (fun ok => processDepositRequest ok)
    (fun ok => processWithdrawalRequest ok)
    (fun ok => processConsolidationRequest ok) ok

private theorem processPendingDeposits {electra : .pectra ≤ fork} (before : fork < .izar)
    (computed : Consensus.processPendingDeposits config checks state electra = .ok after) :
    UnassignedKept state after :=
  processPendingDeposits_of UnassignedKept refl (fun one two => one.trans two)
    (fun ok => applyPendingDeposit before ok) (fun _ _ _ => of_data) computed

private theorem processEffectiveBalanceUpdates
    (computed : Consensus.processEffectiveBalanceUpdates state = .ok after) :
    UnassignedKept state after := by
  refine Consensus.processEffectiveBalanceUpdates_induction (UnassignedKept state)
    (fun _ _ _ before ok => before.trans ?_) (refl state) computed
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  exact setValidatorAt found set id

/-- Every epoch stage but the registry updates keeps the unassigned suffixes. -/
private theorem edge {k : EpochStage} (beforePq : fork < .izar)
    (edge : EpochStage.Edge config checks k state after)
    (other : k ≠ .registry) : UnassignedKept state after := by
  cases k
  case registry => exact absurd rfl other
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processPendingDepositsAtFork_of_before _ _ _ _
        (Nat.lt_trans beforePq (by decide : Fork.izar < .pq))] at edge
      exact processPendingDeposits beforePq edge
    · exact edge ▸ refl _
  case effectiveBalances => exact processEffectiveBalanceUpdates edge
  all_goals exact of_data (congrArg (·.data) (edge.validators_eq
    ⟨nofun, nofun, nofun, fun pq => absurd (Nat.lt_trans beforePq (by decide : Fork.izar < .pq))
      (Nat.not_lt_of_le pq)⟩))

/-- Queueing a validator that is not yet active keeps its activation and exit epochs. -/
private theorem queuePreActivation {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : Consensus.queuePreActivation state electra index = .ok after) :
    UnassignedKept state after := by
  simp only [Consensus.queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  exact trans (of_data rfl) ((setValidator (old := validator) (by exact found) set₂ id).trans
    of_data)

/-- An upgrade to a fork before PQ keeps the unassigned suffixes.

The upgrade to Electra rewrites validators that are not yet active.

It writes neither their activation nor their exit epochs.

The upgrade to PQ exits each validator that is neither registered nor active. -/
theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : Consensus.upgradeNext config checks pre = .ok post)
    (beforePq : post.val.fork < .izar) :
    UnassignedKept pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact of_data (upgradeToAltair_spec upgraded).1
  · subst computed
    exact of_data rfl
  · subst computed
    exact of_data rfl
  · subst computed
    exact of_data rfl
  · obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queued, compounded⟩ := upgraded
    have compoundedKept := foldlM_ok_invariant (UnassignedKept _)
      (fun _ _ _ before ok => before.trans (by
        unfold queueCompoundingExcess at ok
        split at ok
        · split at ok
          · exact queueExcessActiveBalance (liftAccessor_ok.mp ok)
          · cases ok
            exact refl _
        · cases ok
          exact refl _)) (refl _) compounded
    have queuedKept := foldlM_ok_invariant (UnassignedKept _)
      (fun _ _ _ before ok => before.trans (queuePreActivation ok)) (refl _) queued
    exact trans (of_data rfl) (queuedKept.trans compoundedKept)
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact of_data (upgradeToFulu_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact of_data (upgradeToGloas_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact of_data (upgradeHezeFields_lists _).1
  · obtain ⟨_, _, rfl⟩ := computed
    exact (Nat.lt_irrefl _ beforePq).elim
  · obtain ⟨_, _, rfl⟩ := computed
    exact (Nat.lt_irrefl _ (Nat.lt_trans (by decide : Fork.izar < .pq) beforePq)).elim

end UnassignedKept

/-- Block operations append validators with no assigned epoch.

The three folds before the deposits keep the registry size, so the suffix is empty after them.

The remaining operations keep that suffix unassigned, one fold at a time. -/
private theorem newUnassigned_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot} (ok : processOperations config checks state body parentSlot = .ok after) :
    UnassignedFrom state.validators.data.size after := by
  obtain ⟨attested, before, rest⟩ :=
    processOperations_parts_of SameSizes UnassignedKept
      SameSizes.refl (fun one two => one.trans two)
      (fun ok => sameSizes_processProposerSlashing ok)
      (fun ok => sameSizes_processAttesterSlashing ok) (fun ok => sameSizes_processAttestation ok)
      UnassignedKept.refl (fun one two => one.trans two)
      UnassignedKept.processDeposit UnassignedKept.processVoluntaryExit
      UnassignedKept.processBlsToExecutionChange UnassignedKept.processExecutionRequests ok
  apply rest
  rw [← before.1]
  exact unassignedFrom_size attested

/-- Before PQ, a withdrawal request retains unassigned activation and exit epochs. -/
theorem processWithdrawalRequest_epochs_unassigned (_beforePq : fork < .pq) {n : Nat}
    {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (pending : ∀ i v, n ≤ i → state.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH) :
    ∀ i v, n ≤ i → after.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH :=
  UnassignedKept.processWithdrawalRequest ok n pending

/-- A consolidation request retains unassigned activation and exit epochs. -/
theorem processConsolidationRequest_epochs_unassigned {n : Nat} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    (pending : ∀ i v, n ≤ i → state.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH) :
    ∀ i v, n ≤ i → after.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH :=
  UnassignedKept.processConsolidationRequest ok n pending

/-- The epoch step appends validators with no assigned epoch.

The stages before the pending deposits keep the registry size, so the suffix is empty there.

The registry updates are among them, so a new validator gets no activation in the same epoch.

The pending deposits append unassigned validators, and the later stages keep them so. -/
private theorem newUnassigned_processEpoch (beforePq : fork < .izar)
    (computed : processEpoch config checks state = .ok after) :
    UnassignedFrom state.validators.data.size after := by
  obtain ⟨reset, deposited, head, depositedOk, rest⟩ := processEpoch_cut .pendingDeposits computed
  have keeps {k : EpochStage} {a b : BeaconState preset fork}
      (ok : EpochStage.action config checks k a = .ok b) (other : k ≠ .registry) :
      UnassignedKept a b :=
    UnassignedKept.edge beforePq (EpochStage.action_cases.mp ok) other
  have same {k : EpochStage} {a b : BeaconState preset fork}
      (ok : EpochStage.action config checks k a = .ok b)
      (other : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances) :
      b.validators.data.size = a.validators.data.size := by
    rw [(EpochStage.action_cases.mp ok).validators_eq ⟨other.1, other.2.1, other.2.2,
      fun pq => absurd beforePq (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))⟩]
  -- The stages before the pending deposits keep the size of the registry.
  have sizes : reset.validators.data.size = state.validators.data.size :=
    head.transport (fun a b : BeaconState preset fork =>
        b.validators.data.size = a.validators.data.size)
      (fun _ => rfl) (fun one two => two.trans one) fun k member _ _ ok => by
        by_cases registry : k = .registry
        · subst registry
          have := (sameSizes_processRegistryUpdates (EpochStage.action_cases.mp ok)).1
          omega
        · exact same ok ⟨registry, ne_of_mem_of_not_mem member (by decide),
            ne_of_mem_of_not_mem member (by decide)⟩
  have start : UnassignedFrom state.validators.data.size reset :=
    sizes ▸ unassignedFrom_size reset
  have tail := rest.transport UnassignedKept UnassignedKept.refl (fun one two => one.trans two)
    (fun k member _ _ ok => keeps ok (ne_of_mem_of_not_mem member (by decide)))
  exact tail _ (keeps depositedOk nofun _ start)

/-- A slot appends validators with no assigned epoch, through its epoch step if it has one. -/
private theorem newUnassigned_advanceSlot (beforePq : fork < .izar)
    (computed : advanceSlot config checks state = .ok after) :
    UnassignedFrom state.validators.data.size after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedSize : run.cached.validators.data.size = state.validators.data.size := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    exact cachedEq ▸ rfl
  have epochedFrom : UnassignedFrom state.validators.data.size run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact cachedSize ▸ newUnassigned_processEpoch beforePq epochedOk
    · rw [same]
      exact cachedSize ▸ unassignedFrom_size _
  exact UnassignedKept.of_data (same := rfl) _ epochedFrom

/-- Block operations leave newly admitted validators with both epochs unassigned. -/
theorem processOperations_new_validator_epochs_unassigned {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (ok : processOperations config checks state body parentSlot = .ok after) :
    ∀ i v, state.validators.data.size ≤ i → after.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH :=
  newUnassigned_processOperations ok

/-- Before Gloas, a block appends validators with no assigned epoch, in its operations only. -/
private theorem newUnassigned_processBlock {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} (early : fork < .glamsterdam)
    (computed : processBlock config checks engine state block = .ok after) :
    UnassignedFrom state.validators.data.size after := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have kept : UnassignedFrom state.validators.data.size last := by
    rw [← congrArg (·.data.size) (started.validators_eq early)]
    exact processOperations_new_validator_epochs_unassigned operated
  split at synced
  · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
    exact UnassignedKept.of_data (same := rfl) _ kept
  · cases synced
    exact kept

/-- From Electra and before Gloas, a step leaves the validators it appends with no assigned epoch.

A block appends them in its operations.

A slot appends them in the pending deposits of its epoch step, after the registry updates.

The later stages of the epoch step and the upgrades keep them unassigned. -/
theorem Step.new_validators_unassigned {m n : ForkedBeaconState preset}
    (step : Step config checks m n) (early : n.fork < .glamsterdam)
    (electra : .pectra ≤ m.fork) :
    ∀ (i : Nat) (w : Validator), m.state.validators.data.size ≤ i →
      n.state.validators.data[i]? = some w →
      w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  have beforePq : n.fork < .izar := Nat.lt_trans early (by decide)
  have mBefore := Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    exact ((processUpgrades_induction (forked := ⟨m.fork, advanced⟩)
      (property := fun post => post.fork < .izar → .pectra ≤ post.fork ∧
        UnassignedFrom m.state.validators.data.size post.state)
      (fun {pre post} held next late =>
        have earlier := held (Nat.lt_trans post.2 late)
        ⟨Nat.le_trans earlier.1 (Nat.le_of_lt post.2),
          UnassignedKept.of_data (upgradeNext_validators_of_electra earlier.1 next late) _
            earlier.2⟩)
      (fun _ => ⟨electra, newUnassigned_advanceSlot mBefore slotOk⟩) upgrades) beforePq).2
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact newUnassigned_processBlock early run.processedOk

/-- Before Izar, a slot step leaves the validators it appends with no assigned epoch.

It appends them in the pending deposits of its epoch step, after the registry updates.

The later stages of the epoch step and the upgrades keep them unassigned.

From Izar the pending deposits exit a new validator that is not registered.

The upgrade to Izar exits a validator that is neither registered nor active. -/
theorem advanceSlotAcross_new_validators_unassigned {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) (early : n.fork < .izar) :
    ∀ (i : Nat) (w : Validator), m.state.validators.data.size ≤ i →
      n.state.validators.data[i]? = some w →
      w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  have mBefore := Nat.lt_of_le_of_lt (Step.slot (config := config) (checks := checks) ok
    ).chainStep.fork_le early
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  exact (processUpgrades_induction (forked := ⟨m.fork, advanced⟩)
    (property := fun post => post.fork < .izar →
      UnassignedFrom m.state.validators.data.size post.state)
    (fun {pre post} held next late =>
      UnassignedKept.upgradeNext next late _ (held (Nat.lt_trans post.2 late)))
    (fun _ => newUnassigned_advanceSlot mBefore slotOk) upgrades) early

/-- Before Gloas, a block appends validators with no assigned epoch, in its operations only. -/
theorem processBlock_new_validators_unassigned {block : BeaconBlock preset fork}
    (early : fork < .glamsterdam)
    (computed : processBlock config checks engine state block = .ok after) :
    ∀ (i : Nat) (w : Validator), state.validators.data.size ≤ i →
      after.validators.data[i]? = some w →
      w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = FAR_FUTURE_EPOCH :=
  newUnassigned_processBlock early computed

/-- Once the exit of a validator is set, its withdrawable epoch only rises.

It moves only when the later record is slashed.

The states may be of different forks. -/
def WithdrawableKept {f g : Fork} (s : BeaconState preset f) (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v → t.validators.data[i]? = some w →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
        (w.slashed = true ∨ w.withdrawableEpoch = v.withdrawableEpoch)

end EthLib.Consensus
