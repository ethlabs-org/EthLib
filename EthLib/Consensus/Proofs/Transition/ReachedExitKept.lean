module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts

/-!
# Proofs: a block keeps every exit epoch that the current epoch has reached

At every fork, a block never rewrites an exit epoch that is set and at most the current epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- Each validator whose exit epoch is set and at most an epoch keeps that exit epoch. -/
def ReachedExitsKept (epoch : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ (index : Nat) (validator : Validator), state.validators.data[index]? = some validator →
    validator.exitEpoch ≠ FAR_FUTURE_EPOCH → validator.exitEpoch.toNat ≤ epoch →
      ∃ later, after.validators.data[index]? = some later ∧
        later.exitEpoch = validator.exitEpoch

namespace ReachedExitsKept

theorem refl (epoch : Nat) (state : BeaconState preset fork) : ReachedExitsKept epoch state state :=
  fun _ validator found _ _ => ⟨validator, found, rfl⟩

theorem trans {epoch : Nat} {first second third : BeaconState preset fork}
    (one : ReachedExitsKept epoch first second) (two : ReachedExitsKept epoch second third) :
    ReachedExitsKept epoch first third := fun index validator found set reached => by
  obtain ⟨middle, middleFound, same⟩ := one index validator found set reached
  obtain ⟨later, laterFound, same'⟩ :=
    two index middle middleFound (by rw [same]; exact set) (by rw [same]; exact reached)
  exact ⟨later, laterFound, same'.trans same⟩

/-- A step that keeps each assigned exit epoch keeps each reached one. -/
theorem of_lifecycle {epoch : Nat} {s t : BeaconState preset fork}
    (life : RegistryLifecycle s t) : ReachedExitsKept epoch s t :=
  fun index validator found set _ => by
    obtain ⟨later, laterFound, kept⟩ := life.validators index validator found
    exact ⟨later, laterFound, kept.exitEpoch set⟩

end ReachedExitsKept

/-- A step that keeps the slot and each exit epoch the current epoch has reached. -/
private def SlotReached (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ ReachedExitsKept (getCurrentEpoch s).toNat s t

private theorem SlotReached.refl (s : BeaconState preset fork) : SlotReached s s :=
  ⟨rfl, .refl _ s⟩

private theorem SlotReached.trans {s m t : BeaconState preset fork} (one : SlotReached s m)
    (two : SlotReached m t) : SlotReached s t := by
  have epoch : getCurrentEpoch m = getCurrentEpoch s := by simp only [getCurrentEpoch, one.1]
  refine ⟨two.1.trans one.1, one.2.trans ?_⟩
  have := two.2
  rw [epoch] at this
  exact this

private theorem SlotReached.of_frame {s t : BeaconState preset fork} (frame : BlockFrame s t)
    (life : RegistryLifecycle s t) : SlotReached s t :=
  ⟨frame.slot, .of_lifecycle life⟩

/-- A partial withdrawal writes only the exit churn and the pending withdrawals. -/
private theorem registryLifecycle_requestPartialWithdrawal' {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    RegistryLifecycle state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact .of_data rfl
  · cases computed
    exact .refl _

/-- A withdrawal request keeps the state, starts an exit, or queues a partial withdrawal. -/
private theorem withdrawalRequest_reached {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    SlotReached state after := by
  have frame := frame_processWithdrawalRequest ok
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact .of_frame frame (registryLifecycle_initiateValidatorExit exited)
  · exact .of_frame frame (registryLifecycle_requestPartialWithdrawal' withdrawn)

/-- A PQ voluntary exit request keeps the state or starts an exit. -/
private theorem voluntaryExitRequest_reached {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config state pq request = .ok after) :
    SlotReached state after := by
  rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
  · exact .refl _
  · exact ⟨(frame_initiateValidatorExit exited).slot,
      .of_lifecycle (registryLifecycle_initiateValidatorExit exited)⟩

/-- From PQ, a late registration keeps the slot and each reached exit epoch. -/
private theorem lateRegistration_reached {pq : .pq ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (ok : processValidatorPqRegistrationRequestPq state pq request = .ok after) :
    SlotReached state after := by
  have slot : after.slot = state.slot := by
    rcases processValidatorPqRegistrationRequestPq_eq ok with rfl | ⟨-, -, -, -, -, -, -, rfl⟩ <;>
      rfl
  exact ⟨slot, .of_lifecycle (registryLifecycle_lateRegistration ok)⟩

/-- The requests of a parent payload keep the slot and each reached exit epoch. -/
private theorem parentPayload_reached {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    SlotReached state after :=
  processParentExecutionPayload_step_of SlotReached SlotReached.refl
    (fun one two => one.trans two)
    (fun frame same => .of_frame frame (.of_data (by rw [same])))
    (fun ok => withdrawalRequest_reached ok)
    (fun ok => .of_frame (frame_processConsolidationRequest ok)
      (registryLifecycle_processConsolidationRequest ok))
    (fun ok => voluntaryExitRequest_reached ok)
    (fun ok => lateRegistration_reached ok) computed

/-- At every fork, a block keeps each exit epoch that the current epoch has reached. -/
theorem processBlock_reachedExitsKept {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ReachedExitsKept (getCurrentEpoch state).toNat state after := by
  obtain ⟨_, _, -, -, -, first, middle, last⟩ :=
    processBlock_parts_of SlotReached RegistryLifecycle RegistryLifecycle
      (fun started => BlockInputLaws.walk
        { refl := SlotReached.refl
          trans := fun one two => one.trans two
          parentPayload := parentPayload_reached
          header := fun ok =>
            .of_frame (frame_processBlockHeader ok) (registryLifecycle_processBlockHeader ok)
          execution := fun ok => .of_frame (frame_processBlockExecution ok)
            (.of_data (congrArg (·.data) (processBlockExecution_validators ok)))
          randao := fun ok =>
            .of_frame (frame_processRandao ok) (registryLifecycle_processRandao ok)
          eth1 := fun ok =>
            .of_frame (frame_processEth1Data ok) (registryLifecycle_processEth1Data ok) } started)
      (fun ok => registryLifecycleBlockLaws.processOperations ok) .refl
      (fun ok => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
        exact .of_data rfl) computed
  exact first.2.trans (.of_lifecycle (middle.trans last))

/-! ## Runs -/

/-- A later state of a run, of any fork, at a slot no earlier.

Each validator whose exit epoch is set and reached at the earlier state keeps it, at its index.

Reached means at most the current epoch of the earlier state. -/
def ReachedExitsKeptAcross (x y : ForkedBeaconState preset) : Prop :=
  x.state.slot.toNat ≤ y.state.slot.toNat ∧
    ∀ (index : Nat) (validator : Validator), x.state.validators.data[index]? = some validator →
      validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ (getCurrentEpoch x.state).toNat →
        ∃ later, y.state.validators.data[index]? = some later ∧
          later.exitEpoch = validator.exitEpoch

namespace ReachedExitsKeptAcross

theorem refl (x : ForkedBeaconState preset) : ReachedExitsKeptAcross x x :=
  ⟨Nat.le_refl _, fun _ validator found _ _ => ⟨validator, found, rfl⟩⟩

/-- Two later states compose, since the current epoch does not fall as the slot rises. -/
theorem trans {x y z : ForkedBeaconState preset} (one : ReachedExitsKeptAcross x y)
    (two : ReachedExitsKeptAcross y z) : ReachedExitsKeptAcross x z := by
  refine ⟨Nat.le_trans one.1 two.1, fun index validator found set reached => ?_⟩
  obtain ⟨middle, middleFound, same⟩ := one.2 index validator found set reached
  have epochLe : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact Nat.div_le_div_right one.1
  obtain ⟨later, laterFound, same'⟩ := two.2 index middle middleFound
    (by rw [same]; exact set) (by rw [same]; omega)
  exact ⟨later, laterFound, same'.trans same⟩

/-- A step of one fork that keeps the slot or raises it, and keeps each reached exit epoch. -/
theorem of_reached {f : Base.Fork} {s t : BeaconState preset f}
    (slot : s.slot.toNat ≤ t.slot.toNat) (kept : ReachedExitsKept (getCurrentEpoch s).toNat s t) :
    ReachedExitsKeptAcross ⟨f, s⟩ ⟨f, t⟩ :=
  ⟨slot, kept⟩

end ReachedExitsKeptAcross

/-- Every epoch stage keeps each assigned exit epoch, so an epoch keeps each reached one. -/
theorem processEpoch_reachedExitsKept (computed : processEpoch config checks state = .ok after) :
    ReachedExitsKept (getCurrentEpoch state).toNat state after := by
  have life := (processEpoch_trace computed).transport FiniteExitLifecycle .refl
    (fun one two => one.trans two) fun _ _ _ _ ok =>
      (EpochStage.action_cases.mp ok).finiteExitLifecycle
  exact fun index validator found set _ => by
    obtain ⟨later, laterFound, kept⟩ := life.validators index validator found set
    exact ⟨later, laterFound, kept.exitEpoch set⟩

/-- A slot step raises the slot by one and keeps each reached exit epoch. -/
theorem advanceSlot_reachedExitsKept (computed : advanceSlot config checks state = .ok after) :
    ReachedExitsKeptAcross ⟨fork, state⟩ ⟨fork, after⟩ := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epoched : ReachedExitsKept (getCurrentEpoch state).toNat state run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · have kept := processEpoch_reachedExitsKept epochedOk
      rw [cachedEq] at kept
      exact kept
    · rw [same, cachedEq]
      exact .refl _ _
  refine ⟨?_, epoched⟩
  show state.slot.toNat ≤ run.next.toNat
  rw [run.next_toNat]
  omega

/-- The upgrade to PQ sets the exit epoch of a validator to at most the current epoch.

So it keeps an exit epoch that the current epoch has reached.

Each registered validator must have no exit, so that the merge raises no reached exit.

A consolidation source then had no exit, and a reached far exit makes the epoch the far one. -/
theorem upgradeToPq_reachedExitsKept {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok post)
    (registered : RegisteredValidatorsEligible pre (by decide)) :
    ∀ (index : Nat) (validator : Validator), pre.validators.data[index]? = some validator →
      validator.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat →
        ∃ later, post.validators.data[index]? = some later ∧
          later.exitEpoch = validator.exitEpoch := by
  intro index validator found reached
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged computed
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators computed merge)
  obtain ⟨x, xFound, exits⟩ :=
    mergeConsolidationRegistrations_exits merge registered index validator found
  -- The merge keeps the exit: a source had the far exit, so the reached epoch is the far one.
  have exitEq : x.exitEpoch = validator.exitEpoch := by
    rcases exits with ⟨exit, -⟩ | ⟨far, exit, -⟩
    · exact exit
    · have top := (getCurrentEpoch pre).toNat_lt
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      rw [far, farNat] at reached
      rw [exit, far]
      exact UInt64.toNat_inj.mp (by rw [farNat]; omega)
  obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp xFound
  have outside : index < post.validators.data.size := by omega
  refine ⟨post.validators.data[index], Array.getElem?_eq_getElem outside, ?_⟩
  have role := each index inside outside
  rw [mergeConsolidationRegistrations_epoch merge] at role
  -- The upgrade keeps the exit, or lowers it to the current epoch, which it has reached.
  rcases upgradePqValidator_exit role with same | lowered
  · exact same.trans exitEq
  · rw [lowered, exitEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_min]
    omega

/-- An upgrade keeps the slot and each reached exit epoch.

Before PQ it keeps every assigned epoch.

The upgrade to PQ moves an exit epoch only down to the current epoch. -/
theorem upgradeNext_reachedExitsKept {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post)
    -- At Heze, each registered validator has no exit, so a consolidation source had none.
    (registered : ∀ heze : .hegota ≤ pre.fork, pre.fork < .pq →
      RegisteredValidatorsEligible pre.state heze) :
    ReachedExitsKeptAcross pre post.val := by
  have slot := (upgradeFrame_upgradeNext computed).slot
  refine ⟨Nat.le_of_eq (by rw [slot]), ?_⟩
  by_cases beforePq : post.val.fork < .pq
  · have life := registryLifecycle_upgradeNext computed beforePq
    intro index validator found set _
    obtain ⟨later, laterFound, kept⟩ := life.validators index validator found
    exact ⟨later, laterFound, kept.exitEpoch set⟩
  -- Only the upgrade from Heze reaches PQ.
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  case hegota =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    intro index validator found _ reached
    exact upgradeToPq_reachedExitsKept upgraded
      (registered (Nat.le_refl _) (show Fork.hegota < .pq by decide)) index validator found reached
  all_goals
    obtain ⟨_, _, rfl⟩ := computed
    exact (beforePq (by dsimp only; decide)).elim

/-- A chain step keeps each exit epoch that the current epoch has reached, at every fork. -/
theorem ChainStep.reachedExitsKept {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y)
    -- At Heze, each registered validator has no exit, so a consolidation source had none.
    (registered : ∀ heze : .hegota ≤ x.fork, x.fork < .pq →
      RegisteredValidatorsEligible x.state heze) : ReachedExitsKeptAcross x y := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have rest := processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
      (property := fun post => ReachedExitsKeptAcross ⟨_, advanced⟩ post ∧
        ∀ heze : .hegota ≤ post.fork, post.fork < .pq →
          RegisteredValidatorsEligible post.state heze)
      (fun {_ _} ⟨before, held⟩ stepOk =>
        ⟨before.trans (upgradeNext_reachedExitsKept stepOk held),
          fun heze early => upgradeNext_registeredEligible stepOk heze early⟩)
      ⟨.refl _, fun heze early =>
        advanceSlot_registeredEligible early slotOk (registered heze early)⟩
      upgrades
    exact (advanceSlot_reachedExitsKept slotOk).trans rest.1
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact .of_reached (Nat.le_of_eq (by rw [(frame_processBlock blockRun.processedOk).slot]))
      (processBlock_reachedExitsKept blockRun.processedOk)

/-- A run never rewrites an exit epoch that the current epoch of its first state has reached.

Each later state also keeps the exit epochs reached by then, so a reached exit stays fixed. -/
theorem Run.reachedExitsKept {x y : ForkedBeaconState preset} (run : Run config checks x y)
    -- At Heze, each registered validator has no exit, so a consolidation source had none.
    (registered : ∀ heze : .hegota ≤ x.fork, x.fork < .pq →
      RegisteredValidatorsEligible x.state heze) :
    ReachedExitsKeptAcross x y := by
  suffices both : ReachedExitsKeptAcross x y ∧ ∀ heze : .hegota ≤ y.fork, y.fork < .pq →
      RegisteredValidatorsEligible y.state heze from both.1
  induction run with
  | nil => exact ⟨.refl _, registered⟩
  | snoc _ step ih =>
    exact ⟨ih.1.trans (step.chainStep.reachedExitsKept ih.2),
      step.chainStep.registeredEligible ih.2⟩

/-- A run that starts where a run from genesis ends never rewrites a reached exit epoch. -/
theorem Run.reachedExitsKept_of_genesis {g x y : ForkedBeaconState preset}
    (run : Run config checks x y) (shared : Run config checks g x)
    (genesis : Genesis config checks g) : ReachedExitsKeptAcross x y :=
  run.reachedExitsKept (shared.registeredEligible genesis)

end EthLib.Consensus
