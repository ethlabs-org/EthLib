module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
import EthLib.Consensus.Proofs.Transition.ActiveKept
import all EthLib.Consensus.Proofs.Transition.ValidatorStep
import EthLib.Consensus.Proofs.Transition.Committees
import Batteries.Data.UInt

/-!
# Departure charges and the Electra crossing

A departure charge is a validator's effective balance.

It is counted when the validator's unset exit epoch becomes assigned.

Every assigned exit at the end of a run was assigned at its start or charged by it.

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

/-- The pre-Electra churn limit cannot decrease as the number of active validators grows. -/
theorem cohortCap_mono {n m : Nat} (le : n ≤ m) :
    cohortCap config n ≤ cohortCap config m := by
  unfold cohortCap
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.div_le_div_right le) (Nat.le_max_right _ _)⟩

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
        some { index := i, epoch := next.exitEpoch.toNat, amount := v.effectiveBalance.toNat }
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

/-- A step charges each validator whose exit it assigns, at its effective balance before it. -/
theorem _root_.EthLib.Consensus.Step.mem_departureCharges {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {i : Nat} {v w : Validator}
    (before : x.state.validators.data[i]? = some v) (after : y.state.validators.data[i]? = some w)
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH) (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    { index := i, epoch := w.exitEpoch.toNat, amount := v.effectiveBalance.toNat } ∈
        step.departureCharges := by
  refine List.mem_filterMap.mpr ⟨(v, i), ?_, ?_⟩
  · simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using before
  · simp [after, unset, assigned]

/-! ## Exits outside the queue, from PQ

The exception `PqUnqueuedExit` is shared with the other readers of these exits.
-/

/-- A record keeps its exit. -/
private structure FieldsKept (v w : Validator) : Prop where
  exit : w.exitEpoch = v.exitEpoch

private theorem FieldsKept.trans {u v w : Validator} (one : FieldsKept u v)
    (two : FieldsKept v w) : FieldsKept u w :=
  ⟨two.exit.trans one.exit⟩

/-- A step at one fork keeps each assigned exit.

On the ring no PQ step moves an existing assigned exit.

On the ring an exit outside the queue is written only in two ways.

It is written for a new validator, which a deposit appends, or by the upgrade. -/
private structure PqKeep (config : Config) {f : Fork} (s t : BeaconState preset f) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH → ∃ w, t.validators.data[i]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ FieldsKept v w

private theorem PqKeep.refl {f : Fork} (s : BeaconState preset f) : PqKeep config s s :=
  ⟨Nat.le_refl _, fun _ v found assigned =>
    ⟨v, found, assigned, ⟨rfl⟩⟩⟩

private theorem PqKeep.trans {f : Fork} {s t u : BeaconState preset f}
    (one : PqKeep config s t) (two : PqKeep config t u) : PqKeep config s u :=
  ⟨Nat.le_trans one.size_le two.size_le, fun i v found assigned => by
    obtain ⟨m, middle, mAssigned, first⟩ := one.validators i v found assigned
    obtain ⟨w, last, wAssigned, second⟩ := two.validators i m middle mAssigned
    exact ⟨w, last, wAssigned, first.trans second⟩⟩

private theorem PqKeep.of_data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data) : PqKeep config s t :=
  ⟨Nat.le_of_eq (by rw [same]), fun i v found assigned =>
    ⟨v, by rw [same]; exact found, assigned, ⟨rfl⟩⟩⟩

/-- Writing one record keeps the relation when the old record had no exit, or the write keeps it.
-/
private theorem PqKeep.put {f : Fork} {s : BeaconState preset f} {i : Nat}
    {inside : i < s.validators.data.size} {r : Validator}
    (keep : ∀ v, s.validators.data[i]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      r.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ FieldsKept v r) :
    PqKeep config s (s.putValidator i inside r) := by
  refine ⟨by simp [BeaconState.putValidator], fun j v found assigned => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i same
    subst same
    obtain ⟨rAssigned, rest⟩ := keep v found assigned
    exact ⟨r, by simp, rAssigned, rest⟩
  · exact ⟨v, found, assigned, ⟨rfl⟩⟩

private theorem PqKeep.setValidatorAt {f : Fork} {s t : BeaconState preset f} {i : Nat}
    {r : Validator} (set : s.setValidatorAt i r = .ok t)
    (keep : ∀ v, s.validators.data[i]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      r.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ FieldsKept v r) :
    PqKeep config s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  exact .put keep

private theorem PqKeep.setValidator {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {r : Validator} (set : s.setValidator index r = .ok t)
    (keep : ∀ v, s.validators.data[index.toNat]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      r.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ FieldsKept v r) :
    PqKeep config s t :=
  .setValidatorAt (by rwa [← setValidator_eq_setValidatorAt]) keep

/-- A write that keeps the exit of the old record. -/
private theorem PqKeep.setFields {f : Fork} {s t : BeaconState preset f} {i : Nat}
    {v r : Validator} (found : s.validators.data[i]? = some v)
    (set : s.setValidatorAt i r = .ok t) (exit : r.exitEpoch = v.exitEpoch) :
    PqKeep config s t :=
  .setValidatorAt set fun v' found' assigned => by
    obtain rfl : v' = v := Option.some.inj (found'.symm.trans found)
    exact ⟨by rw [exit]; exact assigned, ⟨exit⟩⟩

private theorem pqKeep_initiateValidatorExit {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} (computed : initiateValidatorExit config s index = .ok t) :
    PqKeep config s t := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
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
      exact ⟨assigned, ⟨rfl⟩⟩
  have cancelled : t.validators = run.marked.validators := by
    rw [done, run.validators_result, increaseBalance_validators run.whistleblowerPaidOk,
      increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]
  exact exited.trans (marked.trans (.of_data (congrArg (·.data) cancelled)))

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
    exact ⟨w, read, by rw [exit]; exact assigned, ⟨exit⟩⟩⟩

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

/-- A new validator is pushed past the registry, so every old record stays. -/
private theorem farWrites_addValidatorToRegistry {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (add : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot
      = .ok t) : FarWrites s t := by
  have pushed := addValidatorToRegistry_validators_eq_push add
  refine ⟨by rw [pushed]; simp, fun i old found => ⟨old, ?_, rfl, rfl, fun _ => rfl⟩⟩
  have lt := (Array.getElem?_eq_some_iff.mp found).1
  rw [pushed, Array.getElem?_push_lt lt, ← found, Array.getElem?_eq_getElem lt]

/-- A pending deposit changes nothing, credits a balance, or adds a validator.

Or it adds one and records its key.

Or, from PQ, it adds one that exits at once.

That exit is the new validator's, which had none. -/
private theorem pqKeep_applyPendingDeposit {f : Fork} {s t : BeaconState preset f}
    {d : PendingDeposit} (run : applyPendingDeposit config checks s d = .ok t) :
    PqKeep config s t :=
  applyPendingDeposit_of (PqKeep config) PqKeep.refl (fun one two => one.trans two)
    (fun raised => .of_data (congrArg (·.data) (increaseBalance_validators raised)))
    (fun added => (farWrites_addValidatorToRegistry added).pqKeep)
    (fun _ added position _ _ written => .setValidator written fun v found assigned => by
      rw [addValidatorToRegistry_validators_eq_push added, position,
        Array.getElem?_push_size] at found
      cases found
      exact absurd rfl assigned) run

private theorem pqKeep_updateRegistryEntryElectra {f : Fork} {s t : BeaconState preset f}
    {activation : Epoch} {index : Nat}
    (ok : updateRegistryEntryElectra config activation s index = .ok t) : PqKeep config s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, ok⟩ := ok
  have read := getValidatorAt_eq_ok_iff.mp found
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact .setFields read set rfl
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact pqKeep_initiateValidatorExit exited
  split at ok
  · -- The pass writes the activation epoch, which keeps the exit.
    exact .setFields read (liftAccessor_ok.mp ok) rfl
  · cases ok
    exact .refl _

/-- From PQ, every epoch stage keeps each assigned exit. -/
private theorem pqKeep_epochStage {f : Fork} {k : EpochStage} {s t : BeaconState preset f}
    (pq : .pq ≤ f) (edge : EpochStage.Edge config checks k s t) : PqKeep config s t := by
  cases k
  case registry =>
    obtain ⟨_, _, passed⟩ := processRegistryUpdates_ok_of_pq pq edge
    exact foldlM_ok_invariant (PqKeep config s)
      (fun _ _ _ held ok => held.trans (pqKeep_updateRegistryEntryElectra ok)) (.refl _)
      passed
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processPendingDepositsAtFork] at edge
      exact processPendingDeposits_of (PqKeep config) PqKeep.refl (fun one two => one.trans two)
        (fun step => pqKeep_applyPendingDeposit step) (fun _ _ _ => .of_data rfl) edge
    · exact edge ▸ .refl _
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (PqKeep config s)
      (fun _ _ _ held computed => held.trans ?_) (.refl s) edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, found, _, _, _, _, set⟩ := computed
    exact .setFields (getValidatorAt_eq_ok_iff.mp found) set rfl
  case pendingConsolidations =>
    -- From PQ the pass may raise an effective balance, and keeps every other field.
    simp only [EpochStage.Edge] at edge
    split at edge
    · have kept := (processPendingConsolidations_kept edge).1
      refine ⟨Nat.le_of_not_lt fun lt => ?_, fun i v found assigned => ?_⟩
      · have erased := kept.2.2 t.validators.data.size
        rw [Array.getElem?_eq_none (Nat.le_refl _), Array.getElem?_eq_getElem lt] at erased
        simp at erased
      · obtain ⟨w, read, same⟩ := kept.lookup found
        have exit : w.exitEpoch = v.exitEpoch := congrArg (·.exitEpoch) same
        exact ⟨w, read, exit ▸ assigned, ⟨exit⟩⟩
    · exact edge ▸ .refl _
  all_goals
    exact .of_data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))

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
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact pqKeep_processEpoch pq epochedOk
    · rw [same]
      exact .refl _
  exact cachedKept.trans (epochedKept.trans (.of_data rfl))

private theorem pqKeep_processWithdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config s electra request = .ok t) :
    PqKeep config s t := by
  rcases withdrawalRequest_cases computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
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
  · rcases switchToCompoundingValidator_run_or_credentials switched with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr =>
      have read := getValidator_eq_ok_iff.mp rRead
      exact PqKeep.setValidator rWrite fun v found assigned => by
        obtain rfl := Option.some.inj (found.symm.trans read)
        exact ⟨assigned, ⟨rfl⟩⟩
    have read := getValidator_eq_ok_iff.mp run.validatorOk
    refine (PqKeep.setValidator run.switchedOk fun v found assigned => ?_).trans ?_
    · obtain rfl := Option.some.inj (found.symm.trans read)
      exact ⟨assigned, ⟨rfl⟩⟩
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

private theorem pqKeep_processParentExecutionPayload {f : Fork} {gloas : .glamsterdam ≤ f}
    {s t : BeaconState preset f} {body : BeaconBlockBody preset f}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    PqKeep config s t :=
  processParentExecutionPayload_step_of (fun a b => PqKeep config a b) .refl
    (fun one two => one.trans two) (fun _ same => .of_data (congrArg (·.data) same))
    (fun ok => pqKeep_processWithdrawalRequest ok)
    (fun ok => pqKeep_processConsolidationRequest ok) computed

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
    exact .setFields (getValidatorAt_eq_ok_iff.mp found) written rfl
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
      (fun {_ _ during} _ =>
        absurd during.2 (Nat.not_lt_of_le (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)))
      computed
  exact first.trans (middle.trans last)

/-- A later state of a run keeps each assigned exit assigned.

Either the exit stays, or the upgrade to Izar acts on it.

The upgrade to Izar keeps the assigned exit or sets it to the Izar fork epoch. -/
private structure ExitsKept (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH → ∃ w, t.validators.data[i]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (w.exitEpoch = v.exitEpoch ∨ (.izar ≤ h ∧ w.exitEpoch = config.IZAR_FORK_EPOCH))

private theorem ExitsKept.refl {f : Fork} (s : BeaconState preset f) : ExitsKept config s s :=
  ⟨Nat.le_refl _, fun _ v found assigned => ⟨v, found, assigned, .inl rfl⟩⟩

private theorem ExitsKept.trans {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h} (one : ExitsKept config s t)
    (gh : g ≤ h) (two : ExitsKept config t u) : ExitsKept config s u :=
  ⟨Nat.le_trans one.size_le two.size_le, fun i v found assigned => by
    obtain ⟨m, middle, mAssigned, moved⟩ := one.validators i v found assigned
    obtain ⟨w, last, wAssigned, moved'⟩ := two.validators i m middle mAssigned
    refine ⟨w, last, wAssigned, ?_⟩
    rcases moved' with same | outside
    · rcases moved with same' | ⟨pq, lowered⟩
      · exact .inl (same.trans same')
      · exact .inr ⟨Nat.le_trans pq gh, same.trans lowered⟩
    · exact .inr outside⟩

private theorem ExitsKept.of_lifecycle {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (life : RegistryLifecycle s t) :
    ExitsKept config s t :=
  ⟨life.size_le, fun i v found assigned => by
    obtain ⟨w, read, kept⟩ := life.validators i v found
    exact ⟨w, read, by rw [kept.exitEpoch assigned]; exact assigned,
      .inl (kept.exitEpoch assigned)⟩⟩

private theorem ExitsKept.of_pqKeep {f : Fork} {s t : BeaconState preset f}
    (keep : PqKeep config s t) : ExitsKept config s t :=
  ⟨keep.size_le, fun i v found assigned => by
    obtain ⟨w, read, wAssigned, kept⟩ := keep.validators i v found assigned
    exact ⟨w, read, wAssigned, .inl kept.exit⟩⟩

private theorem exitsKept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (due : upgradeDue config pre = true) (computed : upgradeNext config checks pre = .ok post) :
    ExitsKept config pre.state post.val.state := by
  by_cases beforeIzar : post.val.fork < .izar
  · exact .of_lifecycle
      (registryLifecycle_upgradeNext computed beforeIzar)
  -- Any other upgrade is the direct one from Heze, due at the first slot of the Izar fork epoch.
  have pq : .pq ≤ post.val.fork := by
    have outside := upgradeNext_fork_ne_izar computed
    revert beforeIzar outside
    generalize post.val.fork = f
    cases f <;> decide
  have life := registryLifecycleTo_upgradeNext_pq computed pq
  obtain ⟨state, _, rfl, -, -⟩ := upgradeNext_toPq computed pq
  have epoch : getCurrentEpoch state = config.IZAR_FORK_EPOCH := upgradeDue_izar_epoch due
  refine ⟨life.size_le, fun i v found assigned => ?_⟩
  obtain ⟨w, read, kept⟩ := life.validators i v found
  refine ⟨w, read, fun far => ?_, (kept.exitEpoch assigned).imp_right fun lowered =>
    ⟨Nat.le_trans (by decide) pq, lowered.2.trans epoch⟩⟩
  -- The exit never rises, so it stays assigned.
  have low := UInt64.le_iff_toNat_le.mp (kept.exit_le assigned)
  have bound := v.exitEpoch.toNat_lt
  rw [far] at low
  change 18446744073709551615 ≤ v.exitEpoch.toNat at low
  exact assigned (UInt64.toNat_inj.mp (by change _ = 18446744073709551615; omega))

private theorem exitsKept_chainStep {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) : ExitsKept config first.state last.state := by
  by_cases early : first.fork < .pq
  all_goals cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have head : ExitsKept config first.state advanced := by
      first
        | exact .of_lifecycle (registryLifecycle_advanceSlot early slotOk)
        | exact .of_pqKeep
            (pqKeep_advanceSlot (Nat.le_of_not_lt early) slotOk)
    have rest := processUpgrades_induction_due (forked := ⟨first.fork, advanced⟩)
      (property := fun post => first.fork ≤ post.fork ∧ ExitsKept config advanced post.state)
      (fun {_ post} due held ok => ⟨Nat.le_trans held.1 (Nat.le_of_lt post.property),
        held.2.trans (Nat.le_of_lt post.property) (exitsKept_upgradeNext due ok)⟩)
      ⟨Nat.le_refl _, .refl _⟩ upgrades
    exact head.trans rest.1 rest.2
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    first
      | exact .of_lifecycle (registryLifecycle_processBlock early blockRun.processedOk)
      | exact .of_pqKeep
          (pqKeep_processBlock (Nat.le_of_not_lt early) blockRun.processedOk)

/-- A run keeps each assigned exit assigned, and from PQ outside the queue once it moved. -/
private theorem exitsKept_run {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : ExitsKept config x.state y.state := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    exact ih.trans step.chainStep.fork_le
      (exitsKept_chainStep step.chainStep)

/-- An exit lowered to the Izar fork epoch is outside the queue. -/
private theorem pqUnqueuedExit_of_lowered {h : Fork} {v : Validator}
    (lowered : .izar ≤ h ∧ v.exitEpoch = config.IZAR_FORK_EPOCH) :
    .izar ≤ h ∧ PqUnqueuedExit config v :=
  ⟨lowered.1, .inr (.inl lowered.2)⟩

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
      obtain ⟨w, read, wAssigned, -⟩ :=
        (exitsKept_chainStep (config := config) step.chainStep).validators charge.index v found
          assigned
      exact ⟨w, read, wAssigned⟩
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

/-- Before Izar, every recorded charge names an exit that remains assigned at the endpoint. -/
private theorem departure_charge_exit_of_beforeIzar {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (beforeIzar : y.fork < .izar) (charge : DepartureCharge)
    (member : charge ∈ tail.departureCharges) :
    ∃ v, y.state.validators.data[charge.index]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.exitEpoch.toNat = charge.epoch := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · obtain ⟨v, found, assigned, epoch⟩ :=
        ih (Nat.lt_of_le_of_lt step.chainStep.fork_le beforeIzar) earlier
      obtain ⟨w, foundLater, kept⟩ :=
        (RegistryLifecycle.chainStep step.chainStep beforeIzar).validators charge.index v found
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

/-- `Run.departure_charge_of_assigned`, with the exit outside the queue the PQ fork epoch. -/
theorem departure_charge_of_assigned_lowered
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (old current : Validator)
    (before : x.state.validators.data[i]? = some old)
    (after : y.state.validators.data[i]? = some current)
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    (assigned : current.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ charge ∈ tail.departureCharges, charge.index = i ∧
      (charge.epoch = current.exitEpoch.toNat ∨
        (.izar ≤ y.fork ∧ current.exitEpoch = config.IZAR_FORK_EPOCH)) := by
  induction tail generalizing current with
  | nil =>
    have same : old = current := Option.some.inj (before.symm.trans after)
    exact False.elim (assigned (same ▸ unset))
  | @snoc middle last pre step ih =>
    -- The registry never shrinks, so the validator is present before the last step too.
    have present : i < middle.state.validators.data.size :=
      Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp before).1
        (exitsKept_run (config := config) pre).size_le
    let m := middle.state.validators.data[i]
    have found : middle.state.validators.data[i]? = some m := by simp [m, present]
    by_cases pending : m.exitEpoch = FAR_FUTURE_EPOCH
    · exact ⟨_, List.mem_append_right _ (step.mem_departureCharges found after pending assigned),
        rfl, .inl rfl⟩
    · obtain ⟨charge, member, index, epoch⟩ := ih m found pending
      obtain ⟨w, lastFound, -, moved⟩ :=
        (exitsKept_chainStep (config := config) step.chainStep).validators i m found pending
      obtain rfl : w = current := Option.some.inj (lastFound.symm.trans after)
      refine ⟨charge, List.mem_append_left _ member, index, ?_⟩
      rcases moved with same | outside
      · rcases epoch with epoch | ⟨pq, unqueued⟩
        · exact .inl (by rw [epoch, same])
        · exact .inr ⟨Nat.le_trans pq step.chainStep.fork_le, same.trans unqueued⟩
      · exact .inr outside

/-- An existing validator whose exit becomes assigned has a charge at that exit epoch.

From PQ the exit may since have moved outside the queue, as `PqUnqueuedExit` describes.

The upgrade to Izar keeps the assigned exit or sets it to the PQ fork epoch. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_of_assigned
    -- A run leads from `x` to `y`.
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (old current : Validator)
    -- The validator at position `i` of `x` is `old`.
    (before : x.state.validators.data[i]? = some old)
    -- The validator at position `i` of `y` is `current`.
    (after : y.state.validators.data[i]? = some current)
    -- The exit epoch of `old` is unset.
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    -- The exit epoch of `current` is assigned.
    (assigned : current.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- Some departure charge of the run is at position `i`.
    ∃ charge ∈ tail.departureCharges, charge.index = i ∧
      -- The charge is at the exit epoch of `current`, or from Izar that exit is outside the queue.
      (charge.epoch = current.exitEpoch.toNat ∨
        (.izar ≤ y.fork ∧ PqUnqueuedExit config current)) := by
  obtain ⟨charge, member, index, epoch⟩ :=
    departure_charge_of_assigned_lowered (config := config) tail i old current before after unset
      assigned
  exact ⟨charge, member, index, epoch.imp_right pqUnqueuedExit_of_lowered⟩

/-- Every recorded charge names an exit that remains assigned at the interval endpoint.

The endpoint holds the exit of the charge, or from PQ an exit outside the queue. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_exit
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (charge : DepartureCharge) (member : charge ∈ tail.departureCharges) :
    ∃ v, y.state.validators.data[charge.index]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (v.exitEpoch.toNat = charge.epoch ∨ (.izar ≤ y.fork ∧ PqUnqueuedExit config v)) := by
  suffices strong : ∃ v, y.state.validators.data[charge.index]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (v.exitEpoch.toNat = charge.epoch ∨
        (.izar ≤ y.fork ∧ v.exitEpoch = config.IZAR_FORK_EPOCH)) by
    obtain ⟨v, found, assigned, epoch⟩ := strong
    exact ⟨v, found, assigned, epoch.imp_right pqUnqueuedExit_of_lowered⟩
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · obtain ⟨v, found, assigned, epoch⟩ := ih earlier
      obtain ⟨w, foundLater, wAssigned, moved⟩ :=
        (exitsKept_chainStep (config := config) step.chainStep).validators charge.index v found
          assigned
      refine ⟨w, foundLater, wAssigned, ?_⟩
      rcases moved with same | outside
      · rcases epoch with epoch | ⟨pq, unqueued⟩
        · exact .inl (by rw [same, epoch])
        · exact .inr ⟨Nat.le_trans pq step.chainStep.fork_le, same.trans unqueued⟩
      · exact .inr outside
    · obtain ⟨⟨old, i⟩, _, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · rename_i v found
        split at added
        · rename_i assigned
          cases Option.some.inj added
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at assigned
          exact ⟨v, found, assigned.2, .inl rfl⟩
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
      obtain ⟨w, foundLater, kept, -⟩ :=
        (exitsKept_run (config := config) pre).validators i v found assigned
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

/-- A departure charge of a run splits the run at the step that assigns its exit. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_site {x y : ForkedBeaconState preset}
    -- A run leads from `x` to `y`, and `charge` is a departure charge.
    (tail : Run config checks x y) (charge : DepartureCharge)
    -- The charge is one of the departure charges of the run.
    (member : charge ∈ tail.departureCharges) :
    -- The run is a run `pre` to `a`, a step from `a` to `b`, then a run `post` to `y`.
    ∃ a b, ∃ pre : Run config checks x a, ∃ step : Step config checks a b,
      ∃ post : Run config checks b y, (pre.snoc step).append post = tail ∧
        -- The validator at the charged position is `v` in `a`.
        ∃ v w, a.state.validators.data[charge.index]? = some v ∧
          -- The validator at the charged position is `w` in `b`.
          b.state.validators.data[charge.index]? = some w ∧
          -- The exit epoch of `v` is unset.
          v.exitEpoch = FAR_FUTURE_EPOCH ∧
          -- The exit epoch of `w` is assigned.
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
          -- The charge holds the effective balance of `v`, before the step.
          charge.amount = v.effectiveBalance.toNat ∧
          -- The charge is at the exit epoch of `w`.
          charge.epoch = w.exitEpoch.toNat := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | @snoc a b pre step ih =>
    rcases List.mem_append.mp member with old | added
    · obtain ⟨first, last, initial, call, remaining, equal, witness⟩ := ih old
      refine ⟨first, last, initial, call, remaining.snoc step, ?_, witness⟩
      simp only [Run.append, equal]
    · obtain ⟨⟨v, i⟩, found, charged⟩ := List.mem_filterMap.mp added
      have found : a.state.validators.data[i]? = some v := by
        simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using found
      dsimp only at charged
      split at charged
      · cases charged
      · rename_i w located
        split at charged
        · rename_i assigned
          cases Option.some.inj charged
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at assigned
          exact ⟨a, b, pre, step, .nil, rfl, v, w, found, located,
            assigned.1, assigned.2, rfl, rfl⟩
        · cases charged

/-- Every assigned exit at the end of a run was assigned at its start or charged.

From Izar it may since have moved to the fork epoch, outside the queue. -/
private theorem _root_.EthLib.Consensus.Run.departure_origin_of_fresh
    -- A run from `x` to `y`, and a position `i` of the registry.
    {x y : ForkedBeaconState preset} (tail : Run config checks x y) (i : Nat)
    -- Each step of the run that appends a validator at position `i` gives it no exit epoch.
    (fresh : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ v, u.state.validators.data.size ≤ i →
        w.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH)
    -- The validator at position `i` of `y` is `v`.
    (v : Validator) (found : y.state.validators.data[i]? = some v)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The validator at position `i` of `x` has the same exit epoch.
    --
    -- Or from Izar the exit moved to the fork epoch.
    (∃ old, x.state.validators.data[i]? = some old ∧
      (old.exitEpoch = v.exitEpoch ∨ (.izar ≤ y.fork ∧ v.exitEpoch = config.IZAR_FORK_EPOCH))) ∨
      -- Or some departure charge of the run is at position `i` and at that exit epoch.
      --
      -- From Izar the exit may since have moved to the fork epoch.
      ∃ charge ∈ tail.departureCharges, charge.index = i ∧
        (charge.epoch = v.exitEpoch.toNat ∨
          (.izar ≤ y.fork ∧ v.exitEpoch = config.IZAR_FORK_EPOCH)) := by
  induction tail generalizing v with
  | nil => exact Or.inl ⟨v, found, .inl rfl⟩
  | @snoc middle last pre step ih =>
    by_cases present : i < middle.state.validators.data.size
    · let old := middle.state.validators.data[i]
      have oldFound : middle.state.validators.data[i]? = some old := by simp [old, present]
      by_cases pending : old.exitEpoch = FAR_FUTURE_EPOCH
      · -- The last step assigns the exit, so it charges the validator.
        obtain ⟨charge, member, index, epoch⟩ :=
          departure_charge_of_assigned_lowered (Run.nil.snoc step) i old v oldFound found pending
            assigned
        exact Or.inr ⟨charge, List.mem_append_right _ member, index, epoch⟩
      · -- The last step keeps the exit, which the run before it accounts for.
        --
        -- Or the upgrade to Izar moves it to the fork epoch.
        obtain ⟨w, current, -, moved⟩ :=
          (exitsKept_chainStep (config := config) step.chainStep).validators i old oldFound pending
        obtain rfl : w = v := Option.some.inj (current.symm.trans found)
        have forkLe := step.chainStep.fork_le
        rcases ih (fun step' member => fresh step' (.earlier member step)) old oldFound
          pending with ⟨initial, initialFound, epoch⟩ | ⟨charge, member, index, epoch⟩
        · refine Or.inl ⟨initial, initialFound, ?_⟩
          rcases moved with same | outside
          · rcases epoch with epoch | ⟨izar, unqueued⟩
            · exact .inl (epoch.trans same.symm)
            · exact .inr ⟨Nat.le_trans izar forkLe, same.trans unqueued⟩
          · exact .inr outside
        · refine Or.inr ⟨charge, List.mem_append_left _ member, index, ?_⟩
          rcases moved with same | outside
          · rcases epoch with epoch | ⟨izar, unqueued⟩
            · exact .inl (by rw [epoch, same])
            · exact .inr ⟨Nat.le_trans izar forkLe, same.trans unqueued⟩
          · exact .inr outside
    · -- The last step appends the validator, with no exit.
      exact absurd (fresh step (.last pre step) v (Nat.le_of_not_lt present) found) assigned

/-- Every assigned exit of a validator present at the start was inherited or charged.

From PQ it may since have moved outside the queue. -/
private theorem _root_.EthLib.Consensus.Run.departure_origin
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The position `i` is in the registry of `x`.
    (i : Nat) (inside : i < x.state.validators.data.size)
    -- The validator at position `i` of `y` is `v`.
    (v : Validator) (found : y.state.validators.data[i]? = some v)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- Either `x` holds a validator `old` at the position.
    (∃ old, x.state.validators.data[i]? = some old ∧
      -- It has the exit epoch of `v`, or from Izar `v` exits at the Izar fork epoch.
      (old.exitEpoch = v.exitEpoch ∨ (.izar ≤ y.fork ∧ v.exitEpoch = config.IZAR_FORK_EPOCH))) ∨
      -- Or the run has a departure charge of the position.
      ∃ charge ∈ tail.departureCharges, charge.index = i ∧
        -- The charge has the exit epoch of `v`.
        (charge.epoch = v.exitEpoch.toNat ∨
          -- Or, from Izar, `v` exits at the Izar fork epoch.
          (.izar ≤ y.fork ∧ v.exitEpoch = config.IZAR_FORK_EPOCH)) :=
  -- The registry never shrinks, so no step of the run appends at the position.
  tail.departure_origin_of_fresh i (fun step member _ large _ => by
    obtain ⟨pre, -, -⟩ := tail.contains_split step member
    have := (exitsKept_run (config := config) pre).size_le
    omega) v found assigned

/-- The baseline lookup either selects this exit's charge or falls back to an inherited exit.

From Izar the exit may instead lie outside the queue. -/
theorem _root_.EthLib.Consensus.Run.departure_baseline
    -- A run leads from `x` to `y`.
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The position `i` is inside the registry of `x`, the start of the run.
    (i : Nat) (inside : i < x.state.validators.data.size) (v : Validator)
    -- The validator at position `i` in `y` is `v`.
    (found : y.state.validators.data[i]? = some v)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The result depends on the first departure charge of the run at position `i`.
    match tail.departureCharges.find? (fun c => c.index == i) with
    -- With such a charge, it is at position `i` and at the exit epoch of `v`.
    | some charge => charge.index = i ∧
        (charge.epoch = v.exitEpoch.toNat ∨ (.izar ≤ y.fork ∧ PqUnqueuedExit config v))
    -- Without one, `x` holds a validator at position `i` with the exit epoch of `v`.
    | none => ∃ old, x.state.validators.data[i]? = some old ∧
        (old.exitEpoch = v.exitEpoch ∨ (.izar ≤ y.fork ∧ PqUnqueuedExit config v)) := by
  cases selected : tail.departureCharges.find? (fun c => c.index == i) with
  | some charge =>
    have index : charge.index = i := by simpa using List.find?_some selected
    obtain ⟨w, present, _, epoch⟩ :=
      tail.departure_charge_exit charge (List.mem_of_find?_eq_some selected)
    rw [index] at present
    obtain rfl : w = v := Option.some.inj (present.symm.trans found)
    exact ⟨index, epoch.imp Eq.symm id⟩
  | none =>
    rcases tail.departure_origin i inside v found assigned with
        ⟨old, oldFound, epoch⟩ | charged
    · exact ⟨old, oldFound, epoch.imp_right pqUnqueuedExit_of_lowered⟩
    · obtain ⟨charge, member, index, _⟩ := charged
      exact False.elim ((List.find?_eq_none.mp selected charge member) (by simp [index]))

/-- Before Izar, every assigned exit at the end of a run was assigned at its start or charged.

The charge has the position of the validator and its exit epoch.

From Izar a new validator may enter with an exit, and the upgrade to Izar may move an exit. -/
theorem _root_.EthLib.Consensus.Run.exit_inherited_or_charged
    {x y : ForkedBeaconState preset} (tail : Run config checks x y) (i : Nat) (v : Validator)
    (found : y.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) (beforeIzar : y.fork < .izar) :
    (∃ old, x.state.validators.data[i]? = some old ∧ old.exitEpoch = v.exitEpoch) ∨
      ∃ charge ∈ tail.departureCharges, charge.index = i ∧ charge.epoch = v.exitEpoch.toNat := by
  have notIzar : ¬ .izar ≤ y.fork := Nat.not_le_of_lt beforeIzar
  -- A step before Izar gives each validator that it appends no exit.
  rcases tail.departure_origin_of_fresh i (fun step member w large read => by
      obtain ⟨-, post, -⟩ := tail.contains_split step member
      exact (step.new_validators_unassigned
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforeIzar) i w large read).2)
      v found assigned with
    ⟨old, oldFound, epoch⟩ | ⟨charge, member, index, epoch⟩
  · exact .inl ⟨old, oldFound, epoch.resolve_right fun moved => notIzar moved.1⟩
  · exact .inr ⟨charge, member, index, epoch.resolve_right fun moved => notIzar moved.1⟩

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
  obtain ⟨v, _, _, _, _, found, _, _, validator, rfl⟩ := queuePreActivation_steps ok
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
  rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
  · exact .refl _
  · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queueOk
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, fun _ => rfl⟩⟩

private theorem queues_preActivation_fold (a b : BeaconState preset .pectra)
    (ok : (preActivationIndices a).foldlM
      (fun s i => queuePreActivation s (by decide) i) a = .ok b) :
    ElectraQueuesKept a b := by
  have pending : ∀ index ∈ preActivationIndices a, ∃ v,
      a.validators.data[index.toNat]? = some v ∧ v.activationEpoch = FAR_FUTURE_EPOCH :=
    fun _ member => preActivation_waiting
      (BeaconState.RegistryWithinLimit.indexable (a.validators.size_le (by decide))) member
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
        (a.validators.size_le (by decide)) (.of_lt (by decide) a)).mp listed
      rw [beq_iff_eq.mp equal] at isActive
      obtain ⟨v, found, act⟩ := isActive
      obtain ⟨w, hw, _, _, hb⟩ := kept.validators i v found
      simp [found, hw, hb (Consensus.Internal.assigned_of_active act)]
    · simp [marked]
  unfold getTotalActiveBalance
  rw [epoch, checked, getActiveValidatorIndicesChecked_of_within (state := a)
    (a.validators.size_le (by decide)) (.of_lt (by decide) a _)]
  simp only [bind, Except.bind]
  rw [kept.size] at sum
  simp only [getTotalBalance, kept.size, sum]

/-- The Electra upgrade keeps the epoch and opens the exit queue after every scheduled exit. -/
theorem electra_crossing_queues {pre : BeaconState preset .dencun}
    -- The upgrade to Electra takes `pre` to `post`.
    {post : BeaconState preset .pectra} (ok : upgradeToElectra config pre = .ok post) :
    -- The current epoch stays.
    getCurrentEpoch post = getCurrentEpoch pre ∧
    -- Each assigned exit epoch of `pre` is before the earliest exit epoch of `post`.
    (∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.exitEpoch < post.earliestExitEpoch (by decide)) ∧
    -- The exit balance to consume of `post` is its exit churn limit.
    exitChurnLimitAtFork config post = .ok (post.exitBalanceToConsume (by decide)) ∧
    -- The consolidation balance to consume of `post` is its consolidation churn limit.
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
