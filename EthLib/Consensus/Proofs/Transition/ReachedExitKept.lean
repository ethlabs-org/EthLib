module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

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

end EthLib.Consensus
