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
