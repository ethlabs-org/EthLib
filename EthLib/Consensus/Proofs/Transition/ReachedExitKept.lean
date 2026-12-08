module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: a block keeps every exit epoch that the current epoch has reached

At every fork, a block never rewrites an exit epoch that is set and at most the current epoch.

From PQ a block can set an exit epoch again, through the full exit of a reserve validator.
The reserve holds a validator only before its exit epoch, so that exit is not yet reached.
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

/-- The reserve holds a validator only before its exit epoch. -/
theorem PqDeposits.lt_exitEpoch_of_reserve {forkEpoch epoch : Epoch} {v : Validator}
    (reserve : PqDeposits.reserve forkEpoch v epoch = true) : epoch < v.exitEpoch := by
  simp only [PqDeposits.reserve, isReserveValidator] at reserve
  split at reserve
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at reserve
    exact reserve.2
  split at reserve
  · cases reserve
  split at reserve
  · cases reserve
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at reserve
    exact reserve.1

/-- A full exit from the reserve rewrites only an exit epoch after the current epoch.

It keeps the slot, and every exit epoch that the current epoch has reached. -/
theorem reachedExitsKept_initiateReserveExit {forkEpoch : Epoch} {index : ValidatorIndex}
    (computed : PqDeposits.initiateReserveExit forkEpoch state index = .ok (after, true)) :
    after.slot = state.slot ∧ ReachedExitsKept (getCurrentEpoch state).toNat state after := by
  unfold PqDeposits.initiateReserveExit at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  dsimp only at computed
  split at computed
  · rename_i guard
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at computed
    obtain ⟨_, _, _, set, rfl, _⟩ := computed
    simp only [Bool.and_eq_true] at guard
    have later := PqDeposits.lt_exitEpoch_of_reserve guard.1.1
    have read := getValidator_eq_ok_iff.mp found
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    refine ⟨rfl, fun other old oldFound set reached => ?_⟩
    simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set]
    split
    · -- The validator that exits from the reserve had not reached its exit epoch.
      rename_i same
      subst same
      obtain rfl : old = v := Option.some.inj (oldFound.symm.trans read)
      rw [UInt64.lt_iff_toNat_lt] at later
      omega
    · exact ⟨old, oldFound, rfl⟩
  · cases computed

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

/-- A full exit request from the reserve, a full exit, or a partial withdrawal. -/
private theorem withdrawalRequest_reached {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    SlotReached state after := by
  have frame := frame_processWithdrawalRequest ok
  by_cases before : fork < .pq
  · exact .of_frame frame (registryLifecycle_processWithdrawalRequest before ok)
  have pq : .pq ≤ fork := Nat.le_of_not_lt before
  unfold processWithdrawalRequest at ok
  simp only [pq, decide_true, Bool.true_and, bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals try first
    | (cases ok; exact .refl _)
    | (cases ok; done)
  -- A full exit request of a reserve validator exits it at once.
  · cases ok
    rename_i ran exited
    exact reachedExitsKept_initiateReserveExit ((liftAccessor_ok.mp ran).trans
      (congrArg Except.ok (Prod.ext rfl exited)))
  all_goals first
    | exact .of_frame frame (registryLifecycle_initiateValidatorExit (liftAccessor_ok.mp ok))
    | exact .of_frame frame (registryLifecycle_requestPartialWithdrawal' ok)

/-- A PQ voluntary exit request keeps the state, exits a reserve validator, or starts an exit. -/
private theorem voluntaryExitRequest_reached {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config state pq request = .ok after) :
    SlotReached state after := by
  rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩ | ⟨_, exited⟩
  · exact .refl _
  · exact reachedExitsKept_initiateReserveExit exited
  · exact ⟨(frame_initiateValidatorExit exited).slot,
      .of_lifecycle (registryLifecycle_initiateValidatorExit exited)⟩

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
    (fun ok => voluntaryExitRequest_reached ok) computed

/-- At every fork, a block keeps each exit epoch that the current epoch has reached.

From PQ a block can rewrite an exit epoch, but only that of a reserve validator, which has not
reached it. -/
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

Each validator whose exit epoch is set and at most the current epoch of the earlier state keeps
that exit epoch, at its index. -/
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

So it keeps an exit epoch that the current epoch has reached. -/
theorem upgradeToPq_reachedExitsKept {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok post) :
    ∀ (index : Nat) (validator : Validator), pre.validators.data[index]? = some validator →
      validator.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat →
        ∃ later, post.validators.data[index]? = some later ∧
          later.exitEpoch = validator.exitEpoch := by
  intro index validator found reached
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators computed)
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have outside : index < post.validators.data.size := by omega
  have read : pre.validators.data[index] = validator := by
    rw [Array.getElem?_eq_getElem inside] at found
    exact Option.some.inj found
  refine ⟨post.validators.data[index], Array.getElem?_eq_getElem outside, ?_⟩
  have step := each index inside outside
  rw [read] at step
  unfold upgradePqValidator at step
  simp only [bind, Except.bind, pure, Except.pure] at step
  repeat' split at step
  all_goals try (simp only [Except.ok.injEq] at step; rw [← step])
  all_goals first
    | cases step
    | (show min validator.exitEpoch (getCurrentEpoch pre) = validator.exitEpoch
       apply UInt64.toNat_inj.mp
       rw [UInt64.toNat_min]
       omega)

/-- An upgrade keeps the slot and each reached exit epoch.

Before PQ it keeps every assigned epoch. The upgrade to PQ moves an exit epoch only down to the
current epoch. -/
theorem upgradeNext_reachedExitsKept {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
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
    exact upgradeToPq_reachedExitsKept upgraded index validator found reached
  all_goals
    obtain ⟨_, _, rfl⟩ := computed
    exact (beforePq (by dsimp only; decide)).elim

/-- A chain step keeps each exit epoch that the current epoch has reached, at every fork. -/
theorem ChainStep.reachedExitsKept {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) : ReachedExitsKeptAcross x y := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have rest := processUpgrades_induction
      (property := fun post => ReachedExitsKeptAcross ⟨_, advanced⟩ post)
      (fun {_ _} before stepOk => before.trans (upgradeNext_reachedExitsKept stepOk))
      (.refl _) upgrades
    exact (advanceSlot_reachedExitsKept slotOk).trans rest
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact .of_reached (Nat.le_of_eq (by rw [(frame_processBlock blockRun.processedOk).slot]))
      (processBlock_reachedExitsKept blockRun.processedOk)

/-- A run never rewrites an exit epoch that the current epoch of its first state has reached.

Each later state also keeps the exit epochs reached by then, so a reached exit stays fixed. -/
theorem Run.reachedExitsKept {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    ReachedExitsKeptAcross x y := by
  induction run with
  | nil => exact .refl _
  | snoc _ step ih => exact ih.trans step.chainStep.reachedExitsKept

end EthLib.Consensus
