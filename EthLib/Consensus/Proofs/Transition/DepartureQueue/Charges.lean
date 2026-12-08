module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Committees
import Batteries.Data.UInt
-- `withdrawalRequest_cases_reserve` splits a withdrawal request at every fork, and
-- `registryLifecycle_requestPartialWithdrawal` keeps the registry of its partial case.
import all EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Departure charges and the Electra crossing

A departure charge is a validator's effective balance.

It is counted when the validator's unset exit epoch becomes assigned.

Electra exits spend balance churn, and consolidations spend their own queue's churn.

The balance queues are specified by [EIP-7251].

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The pre-Electra churn limit, in validators, for `size` active validators. -/
def cohortCap (config : Config) (size : Nat) : Nat :=
  -- Before Electra, this validator-count churn bounds the stake that joins a window.
  max config.MIN_PER_EPOCH_CHURN_LIMIT.toNat (size / config.CHURN_LIMIT_QUOTIENT.toNat)

/-- A departure: a validator, its new exit epoch and its effective balance before the step. -/
structure DepartureCharge where
  /-- The position of the validator in the registry. -/
  index : Nat
  /-- The exit epoch that the step assigns. -/
  epoch : Nat
  /-- The effective balance before the step, in Gwei. -/
  amount : Nat

/-- The departure charges of one step, one per validator of its input whose exit it assigns.

A charge reads the effective balance before the step, not after the effective-balance updates. -/
def _root_.EthLib.Consensus.Step.departureCharges {x y : ForkedBeaconState preset}
    (_step : Step config checks x y) : List DepartureCharge :=
  x.state.validators.data.toList.zipIdx.filterMap fun (v, i) =>
    match y.state.validators.data[i]? with
    | none => none
    | some next => if v.exitEpoch == FAR_FUTURE_EPOCH && next.exitEpoch != FAR_FUTURE_EPOCH then
        some ⟨i, next.exitEpoch.toNat, v.effectiveBalance.toNat⟩
      else none

/-- The departure charges of a run, step by step in order. -/
def _root_.EthLib.Consensus.Run.departureCharges {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → List DepartureCharge
  | _, .nil => []
  | _, .snoc pre step => pre.departureCharges ++ step.departureCharges

/-- The departure charges of two runs in turn are those of the first, then the second. -/
theorem _root_.EthLib.Consensus.Run.departureCharges_append {a b c : ForkedBeaconState preset}
    (one : Run config checks a b) (two : Run config checks b c) :
    (one.append two).departureCharges = one.departureCharges ++ two.departureCharges := by
  induction two with
  | nil => simp [Run.append, Run.departureCharges]
  | snoc two step ih => simp only [Run.append, Run.departureCharges, ih, List.append_assoc]

/-! ## Assigned exits stay assigned, at every fork -/

/-- The registry of a later state is at least as long, and keeps each assigned exit assigned.

The epoch itself may move: from PQ the upgrade and a reserve exit can lower it. -/
private structure ExitsAssigned {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      ∃ w, t.validators.data[i]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH

private theorem ExitsAssigned.refl {f : Fork} (s : BeaconState preset f) : ExitsAssigned s s :=
  ⟨Nat.le_refl _, fun _ v found assigned => ⟨v, found, assigned⟩⟩

private theorem ExitsAssigned.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : ExitsAssigned s t) (two : ExitsAssigned t u) : ExitsAssigned s u :=
  ⟨Nat.le_trans one.size_le two.size_le, fun i v found assigned => by
    obtain ⟨w, middle, kept⟩ := one.validators i v found assigned
    exact two.validators i w middle kept⟩

private theorem ExitsAssigned.of_finiteExit {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (life : FiniteExitLifecycle s t) : ExitsAssigned s t :=
  ⟨life.size_le, fun i v found assigned => by
    obtain ⟨w, later, kept⟩ := life.validators i v found assigned
    exact ⟨w, later, by rw [kept.exitEpoch assigned]; exact assigned⟩⟩

private theorem ExitsAssigned.of_lifecycle {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (life : RegistryLifecycle s t) : ExitsAssigned s t :=
  .of_finiteExit life.finiteExit

/-- The guard of the reserve exit admits a validator only before its exit epoch. -/
private theorem epoch_lt_exit_of_reserveExit {forkEpoch epoch : Epoch} {v : Validator}
    (guard : (PqDeposits.reserve forkEpoch v epoch && !PqDeposits.hasSeatValidator v epoch &&
      !PqDeposits.replaced v) = true) :
    epoch < v.exitEpoch := by
  simp only [PqDeposits.reserve, isReserveValidator, PqDeposits.hasSeatValidator,
    EthLib.Consensus.hasSeatValidator, PqDeposits.replaced, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at guard
  obtain ⟨⟨reserve, seat⟩, notReplaced⟩ := guard
  simp only [notReplaced, ↓reduceIte] at reserve seat
  repeat' split at reserve
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true]
    at reserve
  all_goals exact reserve.1

/-- A reserve exit sets the exit to the next epoch, which comes no later than an assigned exit.

So an assigned exit stays assigned, though it may move earlier. -/
private theorem exitsAssigned_initiateReserveExit {f : Fork} {s t : BeaconState preset f}
    {forkEpoch : Epoch} {index : ValidatorIndex}
    (computed : PqDeposits.initiateReserveExit forkEpoch s index = .ok (t, true)) :
    ExitsAssigned s t := by
  unfold PqDeposits.initiateReserveExit at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  dsimp only at computed
  split at computed
  · rename_i guard
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at computed
    obtain ⟨next, nextOk, _, set, rfl, _⟩ := computed
    have before := epoch_lt_exit_of_reserveExit guard
    obtain ⟨_, nextValue⟩ := Uint64.addChecked_ok_iff.mp nextOk
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have read : s.validators.data[index.toNat]? = some v := by
      unfold getValidator at found
      split at found
      · rename_i read
        cases found
        exact read
      · cases found
    refine ⟨by simp [BeaconState.putValidator], fun other old oldFound assigned => ?_⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set]
    split
    · rename_i same
      subst same
      have equal : old = v := Option.some.inj (oldFound.symm.trans read)
      subst equal
      refine ⟨_, rfl, fun far => assigned ?_⟩
      -- The next epoch is at most the assigned exit, which is below the largest epoch.
      have small := UInt64.lt_iff_toNat_lt.mp before
      have top := old.exitEpoch.toNat_lt
      have nextFar : next.toNat = FAR_FUTURE_EPOCH.toNat := congrArg UInt64.toNat far
      have farValue : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have one : (1 : UInt64).toNat = 1 := rfl
      apply UInt64.toNat_inj.mp
      omega
    · exact ⟨old, oldFound, assigned⟩
  · cases computed

/-- The upgrade to PQ keeps every assigned exit assigned: it can only lower it to the fork epoch.
-/
private theorem exitsAssigned_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ExitsAssigned pre post := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok)
  refine ⟨Nat.le_of_eq size.symm, fun i v found assigned => ?_⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have outside : i < post.validators.data.size := by
    have : post.validators.data.size = pre.validators.data.size := size
    omega
  have atIndex : pre.validators.data[i] = v := by
    rw [Array.getElem?_eq_getElem inside] at found
    exact Option.some.inj found
  refine ⟨post.validators.data[i], Array.getElem?_eq_getElem outside, ?_⟩
  have assignedAt := upgradePqValidator_eq (each i inside outside)
  -- An unregistered validator that does not sign takes the smaller of its exit and the fork epoch.
  have lowered : min v.exitEpoch (getCurrentEpoch pre) ≠ FAR_FUTURE_EPOCH := by
    intro far
    apply assigned
    have farValue : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have value : (min v.exitEpoch (getCurrentEpoch pre)).toNat = FAR_FUTURE_EPOCH.toNat :=
      congrArg UInt64.toNat far
    rw [UInt64.min_def] at value
    apply UInt64.toNat_inj.mp
    split at value
    · exact value
    · rename_i later
      rw [UInt64.le_iff_toNat_le] at later
      have top := v.exitEpoch.toNat_lt
      omega
  rw [assignedAt, atIndex]
  split_ifs <;> first | exact assigned | exact lowered

private theorem exitsAssigned_processEpoch {f : Fork} {s t : BeaconState preset f}
    (computed : processEpoch config checks s = .ok t) : ExitsAssigned s t := by
  apply (processEpoch_trace computed).transport (fun a b => ExitsAssigned a b) .refl
    (fun a b => a.trans b)
  intro k _ a b ok
  exact .of_finiteExit (EpochStage.action_cases.mp ok).finiteExitLifecycle

private theorem exitsAssigned_advanceSlot {f : Fork} {s t : BeaconState preset f}
    (computed : advanceSlot config checks s = .ok t) : ExitsAssigned s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedKept : ExitsAssigned s run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact .of_lifecycle (.of_data rfl)
  have epochedKept : ExitsAssigned run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact exitsAssigned_processEpoch epochedOk
    · rw [same]
      exact .refl _
  exact cachedKept.trans (epochedKept.trans (.of_lifecycle (.of_data rfl)))

private theorem exitsAssigned_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    ExitsAssigned pre.state post.val.state := by
  by_cases beforePq : post.val.fork < .pq
  · exact .of_lifecycle (registryLifecycle_upgradeNext computed beforePq)
  -- Only the upgrade from Heze reaches PQ.
  have pq : .pq ≤ post.val.fork := Nat.le_of_not_lt beforePq
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact exitsAssigned_upgradeToPq upgraded
  case pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    first
      | (obtain ⟨_, -, rfl⟩ := computed; exact absurd pq (by dsimp only; decide))
      | cases computed

private theorem exitsAssigned_processWithdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config s electra request = .ok t) :
    ExitsAssigned s t := by
  rcases withdrawalRequest_cases_reserve computed with
    rfl | ⟨_, exited⟩ | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact exitsAssigned_initiateReserveExit exited
  · exact .of_lifecycle (registryLifecycle_initiateValidatorExit exited)
  · exact .of_lifecycle (registryLifecycle_requestPartialWithdrawal withdrawn)

/-- A block keeps every assigned exit assigned, at every fork, reserve exits included. -/
private theorem exitsAssigned_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (computed : processBlock config checks engine s block = .ok t) : ExitsAssigned s t := by
  obtain ⟨_, _, -, -, -, first, middle, last⟩ :=
    processBlock_parts_of (fun a b => ExitsAssigned a b) RegistryLifecycle RegistryLifecycle
      (fun started => BlockInputLaws.walk
        { refl := .refl
          trans := fun one two => one.trans two
          parentPayload := fun ok => processParentExecutionPayload_step_of
            (fun a b => ExitsAssigned a b) .refl (fun one two => one.trans two)
            (fun _ same => .of_lifecycle (.of_data (by rw [same])))
            (fun ok => exitsAssigned_processWithdrawalRequest ok)
            (fun ok => .of_lifecycle (registryLifecycle_processConsolidationRequest ok))
            (fun ok => by
              rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩ | ⟨_, exited⟩
              · exact .refl _
              · exact exitsAssigned_initiateReserveExit exited
              · exact .of_lifecycle (registryLifecycle_initiateValidatorExit exited)) ok
          header := fun ok => .of_lifecycle (registryLifecycle_processBlockHeader ok)
          execution := fun ok => .of_lifecycle (RegistryLifecycle.of_data
            (congrArg (·.data) (processBlockExecution_validators ok)))
          randao := fun ok => .of_lifecycle (registryLifecycle_processRandao ok)
          eth1 := fun ok => .of_lifecycle (registryLifecycle_processEth1Data ok) } started)
      (fun ok => registryLifecycleBlockLaws.processOperations ok) .refl
      (fun ok => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
        exact .of_data rfl) computed
  exact first.trans (.of_lifecycle (middle.trans last))

private theorem exitsAssigned_chainStep {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) : ExitsAssigned first.state last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have rest := processUpgrades_induction
      (property := fun post => ExitsAssigned advanced post.state)
      (fun before ok => before.trans (exitsAssigned_upgradeNext ok)) (.refl advanced) upgrades
    exact (exitsAssigned_advanceSlot slotOk).trans rest
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact exitsAssigned_processBlock blockRun.processedOk

/-- A run keeps every assigned exit assigned, at every fork. -/
private theorem exitsAssigned_run {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : ExitsAssigned x.state y.state := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih => exact ih.trans (exitsAssigned_chainStep step.chainStep)

/-! ## Exits outside the queue, from PQ -/

/-- Scratch stub of the `PqUnqueuedExit` of `ActivationExitOrder` (workbench#2 7507041001).

Delete it when that module defines the predicate.

A reserve exit leaves the activation unassigned and sets the withdrawable epoch to the exit. The
upgrade to PQ lowers an exit to the fork epoch. -/
def PqUnqueuedExit (config : Config) (v : Validator) : Prop :=
  (v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = v.exitEpoch) ∨
    v.exitEpoch = config.PQ_FORK_EPOCH

/-- A record keeps its exit, and keeps an unassigned activation with its withdrawable epoch. -/
private structure FieldsKept (v w : Validator) : Prop where
  exit : w.exitEpoch = v.exitEpoch
  unscheduled : v.activationEpoch = FAR_FUTURE_EPOCH →
    w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.withdrawableEpoch = v.withdrawableEpoch

private theorem FieldsKept.trans {u v w : Validator} (one : FieldsKept u v)
    (two : FieldsKept v w) : FieldsKept u w :=
  ⟨two.exit.trans one.exit, fun far => by
    obtain ⟨far', wd⟩ := one.unscheduled far
    obtain ⟨far'', wd'⟩ := two.unscheduled far'
    exact ⟨far'', wd'.trans wd⟩⟩

private theorem PqUnqueuedExit.of_kept {v w : Validator} (held : PqUnqueuedExit config v)
    (kept : FieldsKept v w) : PqUnqueuedExit config w := by
  rcases held with ⟨far, wd⟩ | fork
  · obtain ⟨far', wd'⟩ := kept.unscheduled far
    exact .inl ⟨far', wd'.trans (wd.trans kept.exit.symm)⟩
  · exact .inr (kept.exit.trans fork)

/-- A step at one fork keeps each assigned exit, or moves it to an exit outside the queue. -/
private structure PqKeep (config : Config) {f : Fork} (s t : BeaconState preset f) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH → ∃ w, t.validators.data[i]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ (FieldsKept v w ∨ PqUnqueuedExit config w)

private theorem PqKeep.refl {f : Fork} (s : BeaconState preset f) : PqKeep config s s :=
  ⟨Nat.le_refl _, fun _ v found assigned =>
    ⟨v, found, assigned, .inl ⟨rfl, fun far => ⟨far, rfl⟩⟩⟩⟩

private theorem PqKeep.trans {f : Fork} {s t u : BeaconState preset f}
    (one : PqKeep config s t) (two : PqKeep config t u) : PqKeep config s u :=
  ⟨Nat.le_trans one.size_le two.size_le, fun i v found assigned => by
    obtain ⟨m, middle, mAssigned, first⟩ := one.validators i v found assigned
    obtain ⟨w, last, wAssigned, second⟩ := two.validators i m middle mAssigned
    refine ⟨w, last, wAssigned, ?_⟩
    rcases second with kept | unqueued
    · rcases first with kept' | unqueued'
      · exact .inl (kept'.trans kept)
      · exact .inr (unqueued'.of_kept kept)
    · exact .inr unqueued⟩

private theorem PqKeep.of_data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data) : PqKeep config s t :=
  ⟨Nat.le_of_eq (by rw [same]), fun i v found assigned =>
    ⟨v, by rw [same]; exact found, assigned, .inl ⟨rfl, fun far => ⟨far, rfl⟩⟩⟩⟩

/-- Writing one record keeps the relation when the old record had no exit, or the write keeps it.
-/
private theorem PqKeep.put {f : Fork} {s : BeaconState preset f} {i : Nat}
    {inside : i < s.validators.data.size} {r : Validator}
    (keep : ∀ v, s.validators.data[i]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      r.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ (FieldsKept v r ∨ PqUnqueuedExit config r)) :
    PqKeep config s (s.putValidator i inside r) := by
  refine ⟨by simp [BeaconState.putValidator], fun j v found assigned => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i same
    subst same
    obtain ⟨rAssigned, rest⟩ := keep v found assigned
    exact ⟨r, by simp, rAssigned, rest⟩
  · exact ⟨v, found, assigned, .inl ⟨rfl, fun far => ⟨far, rfl⟩⟩⟩

private theorem PqKeep.setValidatorAt {f : Fork} {s t : BeaconState preset f} {i : Nat}
    {r : Validator} (set : s.setValidatorAt i r = .ok t)
    (keep : ∀ v, s.validators.data[i]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      r.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ (FieldsKept v r ∨ PqUnqueuedExit config r)) :
    PqKeep config s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  exact .put keep

private theorem PqKeep.setValidator {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {r : Validator} (set : s.setValidator index r = .ok t)
    (keep : ∀ v, s.validators.data[index.toNat]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      r.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ (FieldsKept v r ∨ PqUnqueuedExit config r)) :
    PqKeep config s t :=
  .setValidatorAt (by rwa [← setValidator_eq_setValidatorAt]) keep

/-- A write that keeps the exit, the activation and the withdrawable epoch of the old record. -/
private theorem PqKeep.setFields {f : Fork} {s t : BeaconState preset f} {i : Nat}
    {v r : Validator} (found : s.validators.data[i]? = some v)
    (set : s.setValidatorAt i r = .ok t) (exit : r.exitEpoch = v.exitEpoch)
    (activation : r.activationEpoch = v.activationEpoch)
    (withdrawable : r.withdrawableEpoch = v.withdrawableEpoch) : PqKeep config s t :=
  .setValidatorAt set fun v' found' assigned => by
    obtain rfl : v' = v := Option.some.inj (found'.symm.trans found)
    exact ⟨by rw [exit]; exact assigned, .inl ⟨exit, fun far =>
      ⟨by rw [activation]; exact far, withdrawable⟩⟩⟩

/-- A write at an index whose old record had no exit. -/
private theorem PqKeep.setUnassigned {f : Fork} {s t : BeaconState preset f} {i : Nat}
    {r : Validator} (set : s.setValidatorAt i r = .ok t)
    (far : ∀ v, s.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH) :
    PqKeep config s t :=
  .setValidatorAt set fun v found assigned => absurd (far v found) assigned

private theorem pqKeep_initiateValidatorExit {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} (computed : initiateValidatorExit config s index = .ok t) :
    PqKeep config s t := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · have same := (exitQueue_validators_removed queue).1
    have read : s.validators.data[index.toNat]? = some validator :=
      getValidator_eq_ok_iff.mp found
    refine (PqKeep.of_data (congrArg (·.data) same)).trans
      (.setValidator set fun v found' assigned => ?_)
    rw [same, read] at found'
    exact absurd (Option.some.inj found' ▸ far) assigned

/-- The record that an exit leaves at its index keeps the activation epoch. -/
private theorem activation_initiateValidatorExit {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {v w : Validator}
    (computed : initiateValidatorExit config s index = .ok t)
    (before : getValidator s index = .ok v) (after : getValidator t index = .ok w) :
    w.activationEpoch = v.activationEpoch := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rw [before] at after
    cases after
    rfl
  · rw [before] at found
    cases found
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    rw [getValidator_eq_ok_iff] at after
    simp [BeaconState.putValidator, inside] at after
    rw [← after]

/-- A slashable validator has an assigned activation. -/
private theorem activation_ne_far_of_slashable {v : Validator} {epoch : Epoch}
    (slashable : isSlashableValidator v epoch = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at slashable
  obtain ⟨⟨-, active⟩, before⟩ := slashable
  intro far
  rw [far] at active
  have top := v.withdrawableEpoch.toNat_lt
  have farValue : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [UInt64.le_iff_toNat_le] at active
  rw [UInt64.lt_iff_toNat_lt] at before
  omega

/-- Slashing a slashable validator keeps its exit and its assigned activation. -/
private theorem pqKeep_slashValidator {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex} {v : Validator}
    (found : getValidator s index = .ok v)
    (slashable : isSlashableValidator v (getCurrentEpoch s) = true)
    (computed : slashValidator config s index whistleblower = .ok t) : PqKeep config s t := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have exited := pqKeep_initiateValidatorExit run.exitedOk
  have activation := activation_initiateValidatorExit run.exitedOk found run.validatorOk
  have scheduled : run.validator.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [activation]
    exact activation_ne_far_of_slashable slashable
  have read := getValidator_eq_ok_iff.mp run.validatorOk
  have marked : PqKeep config run.exited run.marked :=
    .setValidator run.markedOk fun v' found' assigned => by
      obtain rfl : v' = run.validator := Option.some.inj (found'.symm.trans read)
      exact ⟨assigned, .inl ⟨rfl, fun far => absurd far scheduled⟩⟩
  have cancelled : t.validators = run.marked.validators := by
    rw [done, run.validators_result, increaseBalance_validators run.lastOk,
      increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]
  exact exited.trans (marked.trans (.of_data (congrArg (·.data) cancelled)))

/-- A reserve exit moves the exit to the next epoch, outside the queue. -/
private theorem pqKeep_initiateReserveExit {f : Fork} {s t : BeaconState preset f}
    {forkEpoch : Epoch} {index : ValidatorIndex}
    (computed : PqDeposits.initiateReserveExit forkEpoch s index = .ok (t, true)) :
    PqKeep config s t := by
  have assignedAll := exitsAssigned_initiateReserveExit computed
  unfold PqDeposits.initiateReserveExit at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  dsimp only at computed
  split at computed
  · rename_i guard
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at computed
    obtain ⟨next, _, _, set, rfl, _⟩ := computed
    have far := PqDeposits.activationEpoch_of_reserveExit guard
    have read : s.validators.data[index.toNat]? = some v := getValidator_eq_ok_iff.mp found
    have kept := PqKeep.setValidator (config := config) set fun v' found' assigned => by
      obtain rfl : v' = v := Option.some.inj (found'.symm.trans read)
      obtain ⟨w, wRead, wAssigned⟩ := assignedAll.validators index.toNat v' read assigned
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      simp [BeaconState.putValidator, inside] at wRead
      rw [← wRead] at wAssigned
      exact ⟨wAssigned, .inr (.inl ⟨far, rfl⟩)⟩
    exact kept
  · cases computed

/-- Writes that keep every exit and withdrawable epoch.

They change an activation only where the exit is unassigned. -/
private structure FarWrites {f : Fork} (s t : BeaconState preset f) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch ∧
      w.withdrawableEpoch = v.withdrawableEpoch ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch)

private theorem FarWrites.refl {f : Fork} (s : BeaconState preset f) : FarWrites s s :=
  ⟨Nat.le_refl _, fun _ v found => ⟨v, found, rfl, rfl, fun _ => rfl⟩⟩

private theorem FarWrites.trans {f : Fork} {s t u : BeaconState preset f}
    (one : FarWrites s t) (two : FarWrites t u) : FarWrites s u :=
  ⟨Nat.le_trans one.size_le two.size_le, fun i v found => by
    obtain ⟨m, middle, e₁, w₁, a₁⟩ := one.validators i v found
    obtain ⟨w, last, e₂, w₂, a₂⟩ := two.validators i m middle
    exact ⟨w, last, e₂.trans e₁, w₂.trans w₁, fun assigned =>
      (a₂ (by rw [e₁]; exact assigned)).trans (a₁ assigned)⟩⟩

private theorem FarWrites.of_data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data) : FarWrites s t :=
  ⟨Nat.le_of_eq (by rw [same]), fun _ v found =>
    ⟨v, by rw [same]; exact found, rfl, rfl, fun _ => rfl⟩⟩

private theorem FarWrites.pqKeep {f : Fork} {s t : BeaconState preset f}
    (writes : FarWrites s t) : PqKeep config s t :=
  ⟨writes.size_le, fun i v found assigned => by
    obtain ⟨w, read, exit, withdrawable, activation⟩ := writes.validators i v found
    exact ⟨w, read, by rw [exit]; exact assigned, .inl ⟨exit, fun far =>
      ⟨(activation assigned).trans far, withdrawable⟩⟩⟩⟩

private theorem FarWrites.put {f : Fork} {s : BeaconState preset f} {i : Nat}
    {inside : i < s.validators.data.size} {r : Validator}
    (keep : ∀ v, s.validators.data[i]? = some v → r.exitEpoch = v.exitEpoch ∧
      r.withdrawableEpoch = v.withdrawableEpoch ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → r.activationEpoch = v.activationEpoch)) :
    FarWrites s (s.putValidator i inside r) := by
  refine ⟨by simp [BeaconState.putValidator], fun j v found => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i same
    subst same
    exact ⟨r, by simp, keep v found⟩
  · exact ⟨v, found, rfl, rfl, fun _ => rfl⟩

private theorem FarWrites.setValidatorAt {f : Fork} {s t : BeaconState preset f} {i : Nat}
    {r : Validator} (set : s.setValidatorAt i r = .ok t)
    (keep : ∀ v, s.validators.data[i]? = some v → r.exitEpoch = v.exitEpoch ∧
      r.withdrawableEpoch = v.withdrawableEpoch ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → r.activationEpoch = v.activationEpoch)) :
    FarWrites s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  exact .put keep

private theorem FarWrites.setValidator {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {r : Validator} (set : s.setValidator index r = .ok t)
    (keep : ∀ v, s.validators.data[index.toNat]? = some v → r.exitEpoch = v.exitEpoch ∧
      r.withdrawableEpoch = v.withdrawableEpoch ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → r.activationEpoch = v.activationEpoch)) :
    FarWrites s t :=
  .setValidatorAt (by rwa [← setValidator_eq_setValidatorAt]) keep

/-- A write at an index past the registry of `s` keeps every record of `s`. -/
private theorem FarWrites.put_fresh {f : Fork} {s m : BeaconState preset f} {j : Nat}
    {inside : j < m.validators.data.size} {r : Validator} (one : FarWrites s m)
    (fresh : s.validators.data.size ≤ j) : FarWrites s (m.putValidator j inside r) := by
  refine ⟨by simpa [BeaconState.putValidator] using one.size_le, fun i v found => ?_⟩
  obtain ⟨w, read, rest⟩ := one.validators i v found
  have lt := (Array.getElem?_eq_some_iff.mp found).1
  have other : j ≠ i := by omega
  exact ⟨w, by simpa [BeaconState.putValidator, other] using read, rest⟩

private theorem farWrites_moveToActiveValidator {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex} {perEpoch amount forkEpoch epoch : UInt64}
    (far : ∀ v, s.validators.data[index.toNat]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH)
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) : FarWrites s t := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at moved
  obtain ⟨_, _, ⟨_, _⟩, _, before, found, _, set, rfl, rfl⟩ := moved
  have read : s.validators.data[index.toNat]? = some before := getValidator_eq_ok_iff.mp found
  have written := FarWrites.setValidator set fun v found' => by
    obtain rfl : v = before := Option.some.inj (found'.symm.trans read)
    exact ⟨rfl, rfl, fun assigned => absurd (far v read) assigned⟩
  refine FarWrites.trans ?_ written
  exact .of_data rfl

private theorem farWrites_schedule {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex} {perEpoch amount forkEpoch epoch : UInt64}
    {path : PqDeposits.Admission}
    (far : ∀ v, s.validators.data[index.toNat]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH)
    (booked : PqDeposits.schedule perEpoch s electra index amount path forkEpoch =
      .ok (t, epoch)) : FarWrites s t := by
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, booked⟩ := bind_ok_iff.mp booked
  have first := farWrites_moveToActiveValidator far moved
  cases path with
  | fromReserve =>
    cases booked
    exact first
  | newValidator =>
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at booked
    obtain ⟨entrant, atIndex, marker, _, _, set, rfl, rfl⟩ := booked
    have read := getValidator_eq_ok_iff.mp atIndex
    exact first.trans (.setValidator set fun v found => by
      obtain rfl : v = entrant := Option.some.inj (found.symm.trans read)
      exact ⟨rfl, rfl, fun _ => rfl⟩)

private theorem farWrites_replaceSmallest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex} {perEpoch amount forkEpoch : UInt64}
    {path : PqDeposits.Admission} {won : Bool}
    (far : ∀ v, s.validators.data[index.toNat]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH)
    (run : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won)) : FarWrites s t := by
  unfold PqDeposits.replaceSmallest at run
  split at run
  · cases run
    exact .refl _
  split at run
  · rename_i old k chosen
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨mid, a⟩, scheduled, _, set, rfl, _⟩ := run
    have first := farWrites_schedule far scheduled
    have atOld := (PqDeposits.replacementTarget_best chosen).1
    refine first.trans (.setValidatorAt set fun v found => ?_)
    obtain ⟨w, read, exit, withdrawable, activation⟩ := first.validators k old atOld
    obtain rfl : v = w := Option.some.inj (found.symm.trans read)
    exact ⟨exit.symm, withdrawable.symm, fun assigned =>
      (activation (by rw [← exit]; exact assigned)).symm⟩
  · cases run
    exact .refl _

private theorem farWrites_applyTopUp {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {churn : BeaconState preset f → Except AccessorError Gwei}
    {forkEpoch : Epoch} {index : ValidatorIndex} {amount : Gwei}
    (ok : PqDeposits.applyTopUp forkEpoch churn s electra index amount = .ok t) :
    FarWrites s t := by
  unfold PqDeposits.applyTopUp at ok
  obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨entrant, found, rest⟩ := bind_ok_iff.mp rest
  have first : FarWrites s credited :=
    .of_data (congrArg (·.data) (increaseBalance_validators credit))
  dsimp only at rest
  split at rest
  · rename_i candidate
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨_, _, _, _, ⟨_, _⟩, replacedOk, rfl⟩ := rest
    have read := getValidator_eq_ok_iff.mp found
    refine first.trans (farWrites_replaceSmallest (fun v found' => ?_) replacedOk)
    obtain rfl : v = entrant := Option.some.inj (found'.symm.trans read)
    exact refillCandidate_exitEpoch candidate
  · cases rest
    exact first

private theorem farWrites_applyPendingDepositPq {f : Fork} {s t : BeaconState preset f}
    {pq : .pq ≤ f} {d : PendingDeposit}
    (run : applyPendingDepositPq config checks s pq d = .ok t) : FarWrites s t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨_, _, top⟩ := run
    exact farWrites_applyTopUp top
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest
    exact .refl _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexOk, added, add, v, _, branch⟩ := rest
  have fresh := (getIndexForNewValidator_ok_iff.mp indexOk).2
  have pushed := addValidatorToRegistry_validators_eq_push add
  have one : FarWrites s added := by
    refine ⟨by rw [pushed]; simp, fun i old found => ⟨old, ?_, rfl, rfl, fun _ => rfl⟩⟩
    have lt := (Array.getElem?_eq_some_iff.mp found).1
    rw [pushed, Array.getElem?_push_lt lt, ← found, Array.getElem?_eq_getElem lt]
  have refund {u : BeaconState preset f} (fast : (do
      let w ← liftAccessor (liftArith (Uint64.addChecked (getCurrentEpoch s)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
      FarWrites s u := by
    simp only [bind_ok_iff, liftAccessor_ok] at fast
    obtain ⟨_, _, set⟩ := fast
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    exact one.put_fresh (by omega)
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
    cases won
    · exact refund finish
    cases finish
    -- The new record has no exit, so the admission may write its activation.
    have newFar : ∀ w, added.validators.data[index.toNat]? = some w →
        w.exitEpoch = FAR_FUTURE_EPOCH := by
      intro w read
      rw [pushed, fresh, Array.getElem?_push_size] at read
      cases read
      rfl
    -- Recording the deposit identity keeps the registry.
    exact (one.trans (farWrites_replaceSmallest newFar replace)).trans (.of_data rfl)
  · exact refund branch

private theorem farWrites_refill {f : Fork} {s t : BeaconState preset f} {perEpoch : Gwei}
    {electra : .pectra ≤ f} (ok : PqDeposits.refill config perEpoch s electra = .ok t) :
    FarWrites s t := by
  unfold PqDeposits.refill at ok
  split at ok
  · cases ok
    exact .refl _
  have main : ∀ (l : List (Validator × Nat)), (∀ e ∈ l, s.validators.data[e.2]? = some e.1 ∧
      e.1.exitEpoch = FAR_FUTURE_EPOCH) → ∀ (m u : BeaconState preset f), FarWrites s m →
      l.foldlM (fun s (v, i) => do
        let index ← liftArith (Uint64.ofNatChecked i)
        return (← PqDeposits.moveToActiveValidator perEpoch s electra index v.effectiveBalance
          config.PQ_FORK_EPOCH).1) m = .ok u → FarWrites s u := by
    intro l
    induction l with
    | nil =>
      intro _ m u held ok
      cases ok
      exact held
    | cons e rest ih =>
      intro members m u held ok
      rw [List.foldlM_cons] at ok
      obtain ⟨n, step, ok⟩ := bind_ok_iff.mp ok
      refine ih (fun x mem => members x (List.mem_cons_of_mem _ mem)) n u ?_ ok
      obtain ⟨v, j⟩ := e
      have member := members (v, j) List.mem_cons_self
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨index, idx, ⟨mid, a⟩, moved, rfl⟩ := step
      rw [liftArith, mapError_ok_iff, Uint64.ofNatChecked_ok_iff] at idx
      -- The entry had no exit at the start, and the writes keep every exit.
      refine held.trans (farWrites_moveToActiveValidator (fun w found => ?_) moved)
      obtain ⟨w', read, exit, -, -⟩ := held.validators j v member.1
      rw [idx.2] at found
      obtain rfl := Option.some.inj (found.symm.trans read)
      rw [exit]
      exact member.2
  exact main _ (fun e mem => mem_refillEntries mem) s t (FarWrites.refl _) ok

private theorem pqKeep_updateRegistryEntryElectra {f : Fork} {s t : BeaconState preset f}
    {activation : Epoch} {index : Nat} (pq : .pq ≤ f)
    (ok : updateRegistryEntryElectra config activation s index = .ok t) : PqKeep config s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, ok⟩ := ok
  have read := getValidatorAt_eq_ok_iff.mp found
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact .setFields read set rfl rfl rfl
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact pqKeep_initiateValidatorExit exited
  split at ok
  · -- From PQ the registry updates activate no validator.
    rename_i eligible
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eligible
    exact absurd eligible.1 (Nat.not_lt_of_le pq)
  · cases ok
    exact .refl _

/-- From PQ, every epoch stage keeps each assigned exit. -/
private theorem pqKeep_epochStage {f : Fork} {k : EpochStage} {s t : BeaconState preset f}
    (pq : .pq ≤ f) (edge : EpochStage.Edge config checks k s t) : PqKeep config s t := by
  cases k
  case registry =>
    obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq edge
    exact (foldlM_ok_invariant (PqKeep config s)
      (fun _ _ _ held ok => held.trans (pqKeep_updateRegistryEntryElectra pq ok)) (.refl s)
      pass).trans (farWrites_refill refill).pqKeep
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
      exact (processPendingDeposits_of
        (applyOne := fun s => applyPendingDepositPq config checks s pq) FarWrites
        FarWrites.refl (fun one two => one.trans two)
        (fun step => farWrites_applyPendingDepositPq step) (fun _ _ _ => .of_data rfl)
        edge).pqKeep
    · exact edge ▸ .refl _
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (PqKeep config s)
      (fun _ _ _ held computed => held.trans ?_) (.refl s) edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, found, _, _, _, _, set⟩ := computed
    exact .setFields (getValidatorAt_eq_ok_iff.mp found) set rfl rfl rfl
  all_goals
    exact .of_data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))

private theorem pqKeep_processEpoch {f : Fork} {s t : BeaconState preset f} (pq : .pq ≤ f)
    (computed : processEpoch config checks s = .ok t) : PqKeep config s t := by
  apply (processEpoch_trace computed).transport (fun a b => PqKeep config a b) .refl
    (fun a b => a.trans b)
  intro k _ a b ok
  exact pqKeep_epochStage pq (EpochStage.action_cases.mp ok)

private theorem pqKeep_advanceSlot {f : Fork} {s t : BeaconState preset f} (pq : .pq ≤ f)
    (computed : advanceSlot config checks s = .ok t) : PqKeep config s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedKept : PqKeep config s run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact .of_data rfl
  have epochedKept : PqKeep config run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact pqKeep_processEpoch pq epochedOk
    · rw [same]
      exact .refl _
  exact cachedKept.trans (epochedKept.trans (.of_data rfl))

private theorem pqKeep_processWithdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config s electra request = .ok t) :
    PqKeep config s t := by
  rcases withdrawalRequest_cases_reserve computed with
    rfl | ⟨_, exited⟩ | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact pqKeep_initiateReserveExit exited
  · exact pqKeep_initiateValidatorExit exited
  · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
      at withdrawn
    obtain ⟨_, _, _, _, withdrawn⟩ := withdrawn
    split at withdrawn
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at withdrawn
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := withdrawn
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      exact .of_data rfl
    · cases withdrawn
      exact .refl _

private theorem pqKeep_processConsolidationRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (computed : processConsolidationRequest config s electra request = .ok t) :
    PqKeep config s t := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, source, _, _, accepted, queued⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    have read := getValidator_eq_ok_iff.mp run.validatorOk
    refine (PqKeep.setValidator run.switchedOk fun v found assigned => ?_).trans ?_
    · obtain rfl := Option.some.inj (found.symm.trans read)
      exact ⟨assigned, .inl ⟨rfl, fun far => ⟨far, rfl⟩⟩⟩
    · obtain ⟨_, same⟩ := queueExcessActiveBalance_writes run.queuedOk
      change PqKeep config run.switched run.queued
      rw [same]
      exact .of_data rfl
  · -- The source of a consolidation had no exit.
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have written := PqKeep.setValidator (config := config) run.writtenOk
      fun v found assigned => by
        change s.validators.data[_]? = some v at found
        obtain rfl := Option.some.inj (found.symm.trans accepted.sourceAt)
        exact absurd accepted.sourceStays assigned
    refine PqKeep.trans ?_ (written.trans (.of_data rfl))
    exact .of_data rfl

private theorem pqKeep_processVoluntaryExitRequest {f : Fork} {s t : BeaconState preset f}
    {pq : .pq ≤ f} {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config s pq request = .ok t) :
    PqKeep config s t := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, exited⟩ | ⟨_, exited⟩
  · exact .refl _
  · exact pqKeep_initiateReserveExit exited
  · exact pqKeep_initiateValidatorExit exited

private theorem pqKeep_processParentExecutionPayload {f : Fork} {gloas : .glamsterdam ≤ f}
    {s t : BeaconState preset f} {body : BeaconBlockBody preset f}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    PqKeep config s t :=
  processParentExecutionPayload_step_of (fun a b => PqKeep config a b) .refl
    (fun one two => one.trans two) (fun _ same => .of_data (congrArg (·.data) same))
    (fun ok => pqKeep_processWithdrawalRequest ok)
    (fun ok => pqKeep_processConsolidationRequest ok)
    (fun ok => pqKeep_processVoluntaryExitRequest ok) computed

/-- From PQ, every block operation keeps each assigned exit. -/
private theorem pqKeepBlockLaws {f : Fork} (pq : .pq ≤ f) :
    BlockOperationLaws (fork := f) config checks
      (fun (s t : BeaconState preset f) => PqKeep config s t) where
  refl := .refl
  trans := fun one two => one.trans two
  proposerSlashing := fun ok => by
    obtain ⟨run, rfl⟩ := processProposerSlashing_steps ok
    exact pqKeep_slashValidator run.proposerOk run.slashable run.nextOk
  attesterSlashing := fun ok =>
    foldlM_slashIfSlashable_rel (fun (s t : BeaconState preset f) => PqKeep config s t) .refl
      (fun one two => one.trans two)
      (fun found slashable slashed => pqKeep_slashValidator found slashable slashed)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
  attestation := fun ok => .of_data (congrArg (·.data) (processAttestation_registry ok).1)
  deposit := fun {_ _ before} _ =>
    absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))
  initiateValidatorExit := pqKeep_initiateValidatorExit
  setValidatorAt := by
    intro _ _ _ old new _ found written _ credentials
    subst credentials
    exact .setFields (getValidatorAt_eq_ok_iff.mp found) written rfl rfl rfl
  executionRequests := fun {_ _ _ electra} _ =>
    absurd electra.2 (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))

private theorem pqKeep_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} (pq : .pq ≤ f)
    (computed : processBlock config checks engine s block = .ok t) : PqKeep config s t := by
  obtain ⟨_, _, -, -, -, first, middle, last⟩ :=
    processBlock_parts_of (fun a b => PqKeep config a b) (fun a b => PqKeep config a b)
      (fun a b => PqKeep config a b)
      (fun started => BlockInputLaws.walk
        { refl := .refl
          trans := fun one two => one.trans two
          parentPayload := fun ok => pqKeep_processParentExecutionPayload ok
          header := fun ok => by
            obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
            exact .of_data rfl
          execution := fun ok =>
            .of_data (congrArg (·.data) (processBlockExecution_validators ok))
          randao := fun ok => by
            obtain ⟨_, rfl⟩ := processRandao_eq ok
            exact .of_data rfl
          eth1 := fun {_ _ before} _ =>
            absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) pq)) } started)
      (fun ok => (pqKeepBlockLaws pq).processOperations ok) .refl
      (fun {_ _ during} _ => absurd during.2 (Nat.not_lt_of_le pq)) computed
  exact first.trans (middle.trans last)

/-- A later state of a run keeps each assigned exit assigned.

The exit stays, or from PQ it moves outside the queue. Once outside the queue it stays there. -/
private structure ExitsKept (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH → ∃ w, t.validators.data[i]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (w.exitEpoch = v.exitEpoch ∨ (.pq ≤ h ∧ PqUnqueuedExit config w)) ∧
      (.pq ≤ f → PqUnqueuedExit config v → PqUnqueuedExit config w)

private theorem ExitsKept.refl {f : Fork} (s : BeaconState preset f) : ExitsKept config s s :=
  ⟨Nat.le_refl _, fun _ v found assigned => ⟨v, found, assigned, .inl rfl, fun _ held => held⟩⟩

private theorem ExitsKept.trans {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h} (one : ExitsKept config s t)
    (fg : f ≤ g) (gh : g ≤ h) (two : ExitsKept config t u) : ExitsKept config s u :=
  ⟨Nat.le_trans one.size_le two.size_le, fun i v found assigned => by
    obtain ⟨m, middle, mAssigned, moved, held⟩ := one.validators i v found assigned
    obtain ⟨w, last, wAssigned, moved', held'⟩ := two.validators i m middle mAssigned
    refine ⟨w, last, wAssigned, ?_, fun pq unqueued => held' (Nat.le_trans pq fg)
      (held pq unqueued)⟩
    rcases moved' with same | outside
    · rcases moved with same' | ⟨pq, unqueued⟩
      · exact .inl (same.trans same')
      · exact .inr ⟨Nat.le_trans pq gh, held' pq unqueued⟩
    · exact .inr outside⟩

private theorem ExitsKept.of_lifecycle {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (early : f < .pq) (life : RegistryLifecycle s t) :
    ExitsKept config s t :=
  ⟨life.size_le, fun i v found assigned => by
    obtain ⟨w, read, kept⟩ := life.validators i v found
    exact ⟨w, read, by rw [kept.exitEpoch assigned]; exact assigned,
      .inl (kept.exitEpoch assigned), fun pq => absurd pq (Nat.not_le_of_lt early)⟩⟩

private theorem ExitsKept.of_pqKeep {f : Fork} {s t : BeaconState preset f} (pq : .pq ≤ f)
    (keep : PqKeep config s t) : ExitsKept config s t :=
  ⟨keep.size_le, fun i v found assigned => by
    obtain ⟨w, read, wAssigned, kept⟩ := keep.validators i v found assigned
    rcases kept with kept | unqueued
    · exact ⟨w, read, wAssigned, .inl kept.exit, fun _ held => held.of_kept kept⟩
    · exact ⟨w, read, wAssigned, .inr ⟨pq, unqueued⟩, fun _ _ => unqueued⟩⟩

/-- The upgrade to PQ keeps each assigned exit, or lowers it to the fork epoch. -/
private theorem exitsKept_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (epoch : getCurrentEpoch pre = config.PQ_FORK_EPOCH)
    (ok : upgradeToPq config pre = .ok post) : ExitsKept config pre post := by
  have assignedAll := exitsAssigned_upgradeToPq ok
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok)
  refine ⟨assignedAll.size_le, fun i v found assigned => ?_⟩
  obtain ⟨w, read, wAssigned⟩ := assignedAll.validators i v found assigned
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have outside := (Array.getElem?_eq_some_iff.mp read).1
  have atIndex : pre.validators.data[i] = v := by
    rw [Array.getElem?_eq_getElem inside] at found
    exact Option.some.inj found
  have atPost : post.validators.data[i] = w := by
    rw [Array.getElem?_eq_getElem outside] at read
    exact Option.some.inj read
  have assignedAt := upgradePqValidator_eq (each i inside outside)
  rw [atIndex, atPost] at assignedAt
  have exit : w.exitEpoch = v.exitEpoch ∨ w.exitEpoch = config.PQ_FORK_EPOCH := by
    rw [assignedAt]
    split_ifs <;> first
      | exact .inl rfl
      | (dsimp only
         rw [UInt64.min_def]
         split
         · exact .inl rfl
         · exact .inr epoch)
  refine ⟨w, read, wAssigned, ?_, fun pq => absurd pq (by decide)⟩
  rcases exit with same | lowered
  · exact .inl same
  · exact .inr ⟨Nat.le_refl _, .inr lowered⟩

private theorem exitsKept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (due : upgradeDue config pre = true) (computed : upgradeNext config checks pre = .ok post) :
    ExitsKept config pre.state post.val.state := by
  by_cases beforePq : post.val.fork < .pq
  · exact .of_lifecycle (Nat.lt_trans post.property beforePq)
      (registryLifecycle_upgradeNext computed beforePq)
  have pq : .pq ≤ post.val.fork := Nat.le_of_not_lt beforePq
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    -- The upgrade is due at the first slot of the PQ fork epoch.
    have epoch : getCurrentEpoch state = config.PQ_FORK_EPOCH := by
      simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true,
        beq_iff_eq] at due
      exact due.2
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact exitsKept_upgradeToPq epoch upgraded
  case pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    first
      | (obtain ⟨_, -, rfl⟩ := computed; exact absurd pq (by dsimp only; decide))
      | cases computed

private theorem exitsKept_chainStep {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) : ExitsKept config first.state last.state := by
  by_cases early : first.fork < .pq
  all_goals cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have head : ExitsKept config first.state advanced := by
      first
        | exact .of_lifecycle early (registryLifecycle_advanceSlot early slotOk)
        | exact .of_pqKeep (Nat.le_of_not_lt early)
            (pqKeep_advanceSlot (Nat.le_of_not_lt early) slotOk)
    have rest := processUpgrades_induction_due (forked := ⟨first.fork, advanced⟩)
      (property := fun post => first.fork ≤ post.fork ∧ ExitsKept config advanced post.state)
      (fun {_ post} due held ok => ⟨Nat.le_trans held.1 (Nat.le_of_lt post.property),
        held.2.trans held.1 (Nat.le_of_lt post.property) (exitsKept_upgradeNext due ok)⟩)
      ⟨Nat.le_refl _, .refl _⟩ upgrades
    exact head.trans (Nat.le_refl _) rest.1 rest.2
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    first
      | exact .of_lifecycle early (registryLifecycle_processBlock early blockRun.processedOk)
      | exact .of_pqKeep (Nat.le_of_not_lt early)
          (pqKeep_processBlock (Nat.le_of_not_lt early) blockRun.processedOk)

/-- A run keeps each assigned exit assigned, and from PQ outside the queue once it moved. -/
private theorem exitsKept_run {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : ExitsKept config x.state y.state := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    exact ih.trans (fork_le_of_chainSteps pre.chainSteps) step.chainStep.fork_le
      (exitsKept_chainStep step.chainStep)

/-- Every recorded charge names an exit that is still assigned at the endpoint, at every fork. -/
private theorem departure_charge_exit_assigned {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (charge : DepartureCharge)
    (member : charge ∈ tail.departureCharges) :
    ∃ v, y.state.validators.data[charge.index]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · obtain ⟨v, found, assigned⟩ := ih earlier
      exact (exitsAssigned_chainStep step.chainStep).validators charge.index v found assigned
    · obtain ⟨⟨old, i⟩, _, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · rename_i v found
        split at added
        · rename_i assigned
          cases Option.some.inj added
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at assigned
          exact ⟨v, found, assigned.2⟩
        · cases added

/-- Before PQ, every recorded charge names an exit that remains assigned at the endpoint. -/
private theorem departure_charge_exit_of_beforePq {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (beforePq : y.fork < .pq) (charge : DepartureCharge)
    (member : charge ∈ tail.departureCharges) :
    ∃ v, y.state.validators.data[charge.index]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.exitEpoch.toNat = charge.epoch := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · obtain ⟨v, found, assigned, epoch⟩ :=
        ih (Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq) earlier
      obtain ⟨w, foundLater, kept⟩ :=
        (RegistryLifecycle.chainStep step.chainStep beforePq).validators charge.index v found
      exact ⟨w, foundLater, by simpa [kept.exitEpoch assigned] using assigned,
        by simpa [kept.exitEpoch assigned] using epoch⟩
    · obtain ⟨⟨old, i⟩, _, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · rename_i v found
        split at added
        · rename_i assigned
          cases Option.some.inj added
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at assigned
          exact ⟨v, found, assigned.2, rfl⟩
        · cases added

/-- An existing validator whose exit becomes assigned has a charge at that exit epoch. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_of_assigned
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (old current : Validator)
    (before : x.state.validators.data[i]? = some old)
    (after : y.state.validators.data[i]? = some current)
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    (assigned : current.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ charge ∈ tail.departureCharges,
      charge.index = i ∧ charge.epoch = current.exitEpoch.toNat := by
  induction tail generalizing current with
  | nil =>
    have same : old = current := Option.some.inj (before.symm.trans after)
    exact False.elim (assigned (same ▸ unset))
  | snoc pre step ih =>
    obtain ⟨middle, found, _⟩ := pre.registryLifecycle.validators i old before
    by_cases pending : middle.exitEpoch = FAR_FUTURE_EPOCH
    · refine ⟨⟨i, current.exitEpoch.toNat, middle.effectiveBalance.toNat⟩,
        List.mem_append_right _ ?_, rfl, rfl⟩
      apply List.mem_filterMap.mpr
      refine ⟨(middle, i), ?_, ?_⟩
      · simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using found
      · simp [after, pending, assigned]
    · obtain ⟨charge, member, index, epoch⟩ := ih middle found pending
      obtain ⟨last, lastFound, kept⟩ :=
        (RegistryLifecycle.chainStep step.chainStep).validators i middle found
      have same : last = current := Option.some.inj (lastFound.symm.trans after)
      refine ⟨charge, List.mem_append_left _ member, index, ?_⟩
      rw [epoch, ← kept.exitEpoch pending, same]

/-- Every recorded charge names an exit that remains assigned at the interval endpoint. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_exit
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (charge : DepartureCharge) (member : charge ∈ tail.departureCharges) :
    ∃ v, y.state.validators.data[charge.index]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.exitEpoch.toNat = charge.epoch := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · obtain ⟨v, found, assigned, epoch⟩ := ih earlier
      obtain ⟨w, foundLater, kept⟩ :=
        (RegistryLifecycle.chainStep step.chainStep).validators charge.index v found
      exact ⟨w, foundLater, by simpa [kept.exitEpoch assigned] using assigned,
        by simpa [kept.exitEpoch assigned] using epoch⟩
    · obtain ⟨⟨old, i⟩, _, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · rename_i v found
        split at added
        · rename_i assigned
          cases Option.some.inj added
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at assigned
          exact ⟨v, found, assigned.2, rfl⟩
        · cases added

/-- An exit already assigned at the reference state is never charged again. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_ne_of_assigned
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (charge : DepartureCharge) (member : charge ∈ tail.departureCharges) :
    charge.index ≠ i := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · exact ih earlier
    · -- The exit stays assigned at every fork, though from PQ its epoch can move.
      obtain ⟨w, foundLater, kept⟩ := (exitsAssigned_run pre).validators i v found assigned
      obtain ⟨⟨old, index⟩, present, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · split at added
        · rename_i pending
          cases Option.some.inj added
          intro equal
          change index = i at equal
          subst index
          have oldFound : _ = some old :=
            (List.mem_zipIdx_iff_getElem?.mp present)
          rw [Array.getElem?_toList] at oldFound
          have same : old = w := Option.some.inj (oldFound.symm.trans foundLater)
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at pending
          exact kept (same ▸ pending.1)
        · cases added

/-- Every assigned exit of a validator present at the start was inherited or charged. -/
private theorem _root_.EthLib.Consensus.Run.departure_origin
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (inside : i < x.state.validators.data.size)
    (v : Validator) (found : y.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    (∃ old, x.state.validators.data[i]? = some old ∧ old.exitEpoch = v.exitEpoch) ∨
      ∃ charge ∈ tail.departureCharges, charge.index = i ∧ charge.epoch = v.exitEpoch.toNat := by
  induction tail generalizing v with
  | nil => exact Or.inl ⟨v, found, rfl⟩
  | @snoc middle last pre step ih =>
    -- The registry never shrinks, so the validator is present before the last step too.
    have present : i < middle.state.validators.data.size :=
      Nat.lt_of_lt_of_le inside pre.registryLifecycle.size_le
    let old := middle.state.validators.data[i]
    have oldFound : middle.state.validators.data[i]? = some old := by simp [old, present]
    by_cases pending : old.exitEpoch = FAR_FUTURE_EPOCH
    · obtain ⟨charge, member, index, epoch⟩ :=
        (Run.nil.snoc step).departure_charge_of_assigned i old v oldFound found pending assigned
      exact Or.inr ⟨charge, List.mem_append_right _ member, index, epoch⟩
    · obtain ⟨w, current, kept⟩ :=
        (RegistryLifecycle.chainStep step.chainStep).validators i old oldFound
      have same : w = v := Option.some.inj (current.symm.trans found)
      have exit : v.exitEpoch = old.exitEpoch := same ▸ kept.exitEpoch pending
      rcases ih old oldFound pending with inherited | charged
      · obtain ⟨initial, initialFound, epoch⟩ := inherited
        exact Or.inl ⟨initial, initialFound, epoch.trans exit.symm⟩
      · obtain ⟨charge, member, index, epoch⟩ := charged
        exact Or.inr ⟨charge, List.mem_append_left _ member, index, by simpa [exit] using epoch⟩

/-- The baseline lookup either selects this exit's charge or falls back to an inherited exit.

The validator must be present at the start of the run. -/
theorem _root_.EthLib.Consensus.Run.departure_baseline
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (inside : i < x.state.validators.data.size) (v : Validator)
    (found : y.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    match tail.departureCharges.find? (fun c => c.index == i) with
    | some charge => charge.index = i ∧ charge.epoch = v.exitEpoch.toNat
    | none => ∃ old, x.state.validators.data[i]? = some old ∧ old.exitEpoch = v.exitEpoch := by
  cases selected : tail.departureCharges.find? (fun c => c.index == i) with
  | some charge =>
    have index : charge.index = i := by simpa using List.find?_some selected
    obtain ⟨w, present, _, epoch⟩ :=
      tail.departure_charge_exit charge (List.mem_of_find?_eq_some selected)
    rw [index] at present
    have same : w = v := Option.some.inj (present.symm.trans found)
    exact ⟨index, by simpa [same] using epoch.symm⟩
  | none =>
    rcases tail.departure_origin i inside v found assigned with inherited | charged
    · exact inherited
    · obtain ⟨charge, member, index, _⟩ := charged
      exact False.elim ((List.find?_eq_none.mp selected charge member) (by simp [index]))

/-- Queueing deposits keeps the queue fields and the effective balances of activated validators. -/
private structure ElectraQueuesKept (a b : BeaconState preset .pectra) : Prop where
  slot : b.slot = a.slot
  exitEpoch : b.earliestExitEpoch = a.earliestExitEpoch
  exitCapacity : b.exitBalanceToConsume = a.exitBalanceToConsume
  consolidationCapacity : b.consolidationBalanceToConsume = a.consolidationBalanceToConsume
  size : b.validators.data.size = a.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), a.validators.data[i]? = some v →
    ∃ w : Validator, b.validators.data[i]? = some w ∧
      w.activationEpoch = v.activationEpoch ∧ w.exitEpoch = v.exitEpoch ∧
      (v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.effectiveBalance = v.effectiveBalance)

private theorem ElectraQueuesKept.refl (a : BeaconState preset .pectra) :
    ElectraQueuesKept a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, fun _ => rfl⟩⟩

private theorem ElectraQueuesKept.trans {a b c : BeaconState preset .pectra}
    (ab : ElectraQueuesKept a b) (bc : ElectraQueuesKept b c) : ElectraQueuesKept a c := by
  refine ⟨bc.slot.trans ab.slot, bc.exitEpoch.trans ab.exitEpoch,
    bc.exitCapacity.trans ab.exitCapacity,
    bc.consolidationCapacity.trans ab.consolidationCapacity, bc.size.trans ab.size, ?_⟩
  intro i v found
  obtain ⟨w, hw, ha, he, hb⟩ := ab.validators i v found
  obtain ⟨z, hz, hza, hze, hzb⟩ := bc.validators i w hw
  exact ⟨z, hz, hza.trans ha, hze.trans he,
    fun assigned => (hzb (ha ▸ assigned)).trans (hb assigned)⟩

private theorem queues_preActivation {a b : BeaconState preset .pectra}
    {index : ValidatorIndex}
    (pending : ∀ v, a.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH)
    (ok : queuePreActivation a (by decide) index = .ok b) : ElectraQueuesKept a b := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok balance
  obtain ⟨inside, rfl⟩ := setValidator_ok validator
  have read : a.validators.data[index.toNat]? = some v := by
    unfold getValidator at found
    split at found <;> simp_all
  refine ⟨rfl, rfl, rfl, rfl, by simp [BeaconState.putValidator, BeaconState.putBalance], ?_⟩
  intro i old oldFound
  simp only [BeaconState.putValidator, BeaconState.putBalance,
    Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i equal
    subst i
    have same := Option.some.inj (oldFound.symm.trans read)
    subst old
    exact ⟨{ v with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH },
      rfl, rfl, rfl, fun assigned => False.elim (assigned (pending v read))⟩
  · exact ⟨old, oldFound, rfl, rfl, fun _ => rfl⟩

private theorem queues_compounding {a b : BeaconState preset .pectra} {index : Nat}
    (ok : queueCompoundingExcess a (by decide) index = .ok b) : ElectraQueuesKept a b := by
  unfold queueCompoundingExcess at ok
  split at ok
  · split at ok
    · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes (liftAccessor_ok.mp ok)
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, fun _ => rfl⟩⟩
    · cases ok
      exact .refl _
  · cases ok
    exact .refl _

private theorem queues_preActivation_fold (a b : BeaconState preset .pectra)
    (ok : (preActivationIndices a).foldlM
      (fun s i => queuePreActivation s (by decide) i) a = .ok b) :
    ElectraQueuesKept a b := by
  have pending : ∀ index ∈ preActivationIndices a, ∃ v,
      a.validators.data[index.toNat]? = some v ∧ v.activationEpoch = FAR_FUTURE_EPOCH :=
    fun _ member => preActivation_waiting
      (BeaconState.RegistryWithinLimit.indexable (a.validators.bound (by decide))) member
  generalize hs : preActivationIndices a = xs at ok
  rw [hs] at pending
  have run : ∀ (xs : List ValidatorIndex) (s t : BeaconState preset .pectra),
      (∀ index ∈ xs, ∃ v, a.validators.data[index.toNat]? = some v ∧
        v.activationEpoch = FAR_FUTURE_EPOCH) → ElectraQueuesKept a s →
      xs.foldlM (fun s i => queuePreActivation s (by decide) i) s = .ok t →
      ElectraQueuesKept a t := by
    intro xs
    induction xs with
    | nil => intro s t _ kept ok; cases ok; exact kept
    | cons i rest ih =>
      intro s t pending kept ok
      obtain ⟨m, step, tail⟩ := bind_ok_iff.mp ok
      have queued := queues_preActivation (a := s) (b := m) (index := i) (by
        intro v found
        obtain ⟨old, oldFound, waiting⟩ := pending i (by simp)
        obtain ⟨w, hw, ha, _, _⟩ := kept.validators i.toNat old oldFound
        have same := Option.some.inj (found.symm.trans hw)
        exact same ▸ ha.trans waiting) step
      exact ih m t (fun i hi => pending i (List.mem_cons_of_mem _ hi))
        (kept.trans queued) tail
  exact run xs a b pending (.refl a) ok

private theorem ElectraQueuesKept.active {a b : BeaconState preset .pectra}
    (kept : ElectraQueuesKept a b) (bound : Epoch) : ActiveKept bound a b := by
  intro epoch _ i
  cases found : a.validators.data[i]? with
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp found
    simp [isActiveAt, found, Array.getElem?_eq_none (kept.size ▸ outside)]
  | some v =>
    obtain ⟨w, hw, ha, he, _⟩ := kept.validators i v found
    simp [isActiveAt, found, hw, isActiveValidator, ha, he]

private theorem ElectraQueuesKept.total {a b : BeaconState preset .pectra}
    (kept : ElectraQueuesKept a b) : getTotalActiveBalance b = getTotalActiveBalance a := by
  have epoch : getCurrentEpoch b = getCurrentEpoch a := by
    simp only [getCurrentEpoch, kept.slot]
  have active := kept.active (getCurrentEpoch a)
  have checked := active.getActiveValidatorIndicesChecked_eq (UInt64.le_refl _)
  have sum : sumMarked b.validators.data
      (markIndices b.validators.data.size (getActiveValidatorIndices a (getCurrentEpoch a))) =
      sumMarked a.validators.data
      (markIndices a.validators.data.size (getActiveValidatorIndices a (getCurrentEpoch a))) := by
    rw [sumMarked_eq_sum, sumMarked_eq_sum, kept.size]
    congr 1
    apply List.map_congr_left
    intro i member
    by_cases marked : (markIndices a.validators.data.size
        (getActiveValidatorIndices a (getCurrentEpoch a)))[i]?.getD false = true
    · have inside := List.mem_range.mp member
      rw [getElem?_markIndices, ite_eq_left inside, Option.getD_some,
        List.any_eq_true] at marked
      obtain ⟨index, listed, equal⟩ := marked
      have isActive := (mem_getActiveValidatorIndices (state := a)
        (a.validators.bound (by decide))).mp listed
      rw [beq_iff_eq.mp equal] at isActive
      obtain ⟨v, found, act⟩ := isActive
      obtain ⟨w, hw, _, _, hb⟩ := kept.validators i v found
      simp [found, hw, hb (Consensus.Internal.assigned_of_active act)]
    · simp [marked]
  unfold getTotalActiveBalance
  rw [epoch, checked, getActiveValidatorIndicesChecked_of_within (state := a)
    (a.validators.bound (by decide))]
  simp only [bind, Except.bind]
  rw [kept.size] at sum
  simp only [getTotalBalance, kept.size, sum]

/-- The Electra upgrade keeps the epoch and opens the exit queue after every exit already scheduled.

Both queues start with the churn limits of the upgraded state. -/
theorem electra_crossing_queues {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (ok : upgradeToElectra config pre = .ok post) :
    getCurrentEpoch post = getCurrentEpoch pre ∧
    (∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.exitEpoch < post.earliestExitEpoch (by decide)) ∧
    exitChurnLimit config post = .ok (post.exitBalanceToConsume (by decide)) ∧
    getConsolidationChurnLimit config post =
      .ok (post.consolidationBalanceToConsume (by decide)) := by
  simp only [upgradeToElectra, bind_ok_iff] at ok
  obtain ⟨activation, activationOk, earliest, earliestOk, exitRate, exitOk,
    consolidationRate, consolidationOk, middle, queued, compounded⟩ := ok
  -- Both folds preserve the initialized queues and the active balance used to fill them.
  have first := queues_preActivation_fold _ _ queued
  have kept := foldlM_ok_invariant (ElectraQueuesKept _)
    (fun _ _ _ before step => before.trans (queues_compounding step)) first compounded
  refine ⟨by simpa only [getCurrentEpoch, carryFields] using
      congrArg (computeEpochAtSlot preset) kept.slot,
    ?_, ?_, ?_⟩
  · intro i v found assigned
    rw [kept.exitEpoch]
    have latest : ∀ (vs : List Validator) (start : UInt64),
        start ≤ vs.foldl (fun latest validator =>
          if validator.exitEpoch = FAR_FUTURE_EPOCH then latest
          else max latest validator.exitEpoch) start ∧
        ∀ w ∈ vs, w.exitEpoch ≠ FAR_FUTURE_EPOCH →
          w.exitEpoch ≤ vs.foldl (fun latest validator =>
            if validator.exitEpoch = FAR_FUTURE_EPOCH then latest
            else max latest validator.exitEpoch) start := by
      intro vs
      induction vs with
      | nil => intro start; exact ⟨UInt64.le_refl _, by simp⟩
      | cons w rest ih =>
        intro start
        obtain ⟨monotone, members⟩ := ih
          (if w.exitEpoch = FAR_FUTURE_EPOCH then start else max start w.exitEpoch)
        have startLe : start ≤
            (if w.exitEpoch = FAR_FUTURE_EPOCH then start else max start w.exitEpoch) := by
          split
          · exact UInt64.le_refl _
          · rw [UInt64.le_iff_toNat_le, UInt64.toNat_max]
            exact Nat.le_max_left _ _
        refine ⟨UInt64.le_trans startLe monotone, ?_⟩
        intro u member set
        rcases List.mem_cons.mp member with rfl | member
        · apply UInt64.le_trans _ monotone
          rw [ite_eq_right set, UInt64.le_iff_toNat_le, UInt64.toNat_max]
          exact Nat.le_max_right _ _
        · exact members u member set
    have bound := (latest pre.validators.data.toList activation).2 v
      (by simpa using Array.mem_of_getElem? found) assigned
    have addition := Uint64.addChecked_ok_iff.mp
      (mapError_ok_iff.mp (liftAccessor_ok.mp earliestOk))
    rw [← Array.foldl_toList] at addition
    change v.exitEpoch < earliest
    rw [UInt64.lt_iff_toNat_lt]
    have := UInt64.le_iff_toNat_le.mp bound
    simp only [UInt64.reduceToNat] at addition
    exact Nat.lt_of_le_of_lt this (by rw [addition.2]; exact Nat.lt_succ_self _)
  · have same := kept.total
    rw [kept.exitCapacity]
    change getActivationExitChurnLimit config post = .ok exitRate
    unfold getActivationExitChurnLimit getBalanceChurnLimit
    rw [same]
    exact liftAccessor_ok.mp exitOk
  · have same := kept.total
    rw [kept.consolidationCapacity]
    change getConsolidationChurnLimit config post = .ok consolidationRate
    unfold getConsolidationChurnLimit getActivationExitChurnLimit getBalanceChurnLimit
    rw [same]
    exact liftAccessor_ok.mp consolidationOk

/-- A run from before Electra that reaches it splits at one step from a fork before Electra. -/
theorem split_electra_crossing {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (early : x.fork < .pectra) (late : .pectra ≤ y.fork) :
    ∃ u v, ∃ head : Run config checks x u, ∃ step : Step config checks u v,
      ∃ rest : Run config checks v y,
        u.fork < .pectra ∧ .pectra ≤ v.fork ∧ (head.snoc step).append rest = tail := by
  induction tail with
  | nil => exact False.elim (Nat.not_lt_of_ge late early)
  | @snoc middle last pre step ih =>
    by_cases crossed : .pectra ≤ middle.fork
    · obtain ⟨u, v, head, crossing, rest, before, after, same⟩ := ih crossed
      exact ⟨u, v, head, crossing, rest.snoc step, before, after,
        congrArg (fun run => run.snoc step) same⟩
    · exact ⟨middle, last, pre, step, .nil, Nat.lt_of_not_ge crossed, late, rfl⟩

end EthLib.Consensus.DirectSafety
