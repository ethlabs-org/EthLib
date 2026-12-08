module

public import EthLib.Consensus.Proofs.Transition.EligibilityAssigned
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.SyncAggregate
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Slot
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.Trace
import Batteries.Data.UInt

/-!
# Proofs: a block keeps the end of the consolidation queue from moving back

From PQ the end of the consolidation queue, `earliestConsolidationEpoch`, is also the booking of a
deposit or a refill.

`EligibilityAssigned` shows that an epoch and a slot never move it back.

This module shows the same for a block, and bounds how far a block can move it on.

Each booking charges at most its amount over its own churn rate, plus one epoch.

A PQ run then charges at most `blockCharge` per block and an epoch charge per elapsed epoch.

The epoch charge is a hypothesis, `EpochCharged`, which lane C's per-epoch bound discharges.

A run that crosses from Heze to PQ starts its bound at the first PQ state.

A ceiling strictly below `FAR_FUTURE_EPOCH` keeps the queue end below it, and a control shows
that an anchor one booking below FAR can book onto FAR.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## The upper charge of one booking -/

/-- The epochs that one booking can add past the later of the queue end and the first epoch. -/
def bookingCharge (amount rate : Nat) : Nat := amount / rate + 1

/-- A booking lands at most its charge past the later of the queue end and the first epoch.

The charge is the amount over the churn rate of the booking, plus one. -/
theorem churnQueue_le_charge {earliest first rate available amount epoch left : UInt64}
    (computed : churnQueue earliest first rate available amount = .ok (epoch, left)) :
    epoch.toNat ≤ (max earliest first).toNat + bookingCharge amount.toNat rate.toNat := by
  obtain ⟨later, spent, landed⟩ := churnQueue_spend computed
  rw [UInt64.le_iff_toNat_le] at later
  unfold bookingCharge
  rcases landed with same | short
  · rw [same]; exact Nat.le_add_right _ _
  -- The queue moved on by `k` epochs, and the churn `k * C` paid at most the amount plus `C`.
  have positive : 0 < rate.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) short
  have paid : (epoch.toNat - (max earliest first).toNat - 1) * rate.toNat ≤ amount.toNat := by
    have := Nat.sub_one_mul (epoch.toNat - (max earliest first).toNat) rate.toNat
    omega
  have := (Nat.le_div_iff_mul_le positive).mpr paid
  omega

/-! ## The relation that a block keeps -/

/-- The end of the queue does not move back, and moves past the later of its old value and a first
epoch by at most a charge. -/
def ConsolidationCharged (electra : .pectra ≤ fork) (first charge : Nat)
    (s t : BeaconState preset fork) : Prop :=
  EarliestLe electra s t ∧
    (t.earliestConsolidationEpoch electra).toNat ≤
      max (s.earliestConsolidationEpoch electra).toNat first + charge

namespace ConsolidationCharged

variable {electra : .pectra ≤ fork}

theorem refl (first : Nat) (s : BeaconState preset fork) :
    ConsolidationCharged electra first 0 s s :=
  ⟨UInt64.le_refl _, by omega⟩

/-- Charges add up along a run, against one first epoch. -/
theorem trans {first one two : Nat} {s m t : BeaconState preset fork}
    (head : ConsolidationCharged electra first one s m)
    (tail : ConsolidationCharged electra first two m t) :
    ConsolidationCharged electra first (one + two) s t :=
  ⟨UInt64.le_trans head.1 tail.1, by have := head.2; have := tail.2; omega⟩

/-- A later first epoch and a larger charge keep the relation. -/
theorem mono {first first' charge charge' : Nat} {s t : BeaconState preset fork}
    (held : ConsolidationCharged electra first charge s t) (firstLe : first ≤ first')
    (chargeLe : charge ≤ charge') : ConsolidationCharged electra first' charge' s t :=
  ⟨held.1, by have := held.2; omega⟩

/-- A step that keeps the end of the queue charges nothing. -/
theorem of_eq {first : Nat} {s t : BeaconState preset fork}
    (same : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch) :
    ConsolidationCharged electra first 0 s t := by
  unfold ConsolidationCharged EarliestLe
  rw [same]
  exact ⟨UInt64.le_refl _, by omega⟩

end ConsolidationCharged

/-! ## Every block step but a consolidation request keeps the end of the queue -/

/-- The end of the consolidation queue is the same after the step. -/
private def CursorKept (electra : .pectra ≤ fork) (s t : BeaconState preset fork) : Prop :=
  t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra

private theorem CursorKept.trans {electra : .pectra ≤ fork} {s m t : BeaconState preset fork}
    (one : CursorKept electra s m) (two : CursorKept electra m t) : CursorKept electra s t :=
  Eq.trans two one


private theorem ConsolidationCharged.of_kept {electra : .pectra ≤ fork} {first : Nat}
    {s t : BeaconState preset fork} (kept : CursorKept electra s t) :
    ConsolidationCharged electra first 0 s t := by
  unfold ConsolidationCharged EarliestLe
  rw [kept]
  exact ⟨UInt64.le_refl _, by omega⟩

private theorem CursorKept.foldlM {electra : .pectra ≤ fork} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ s x t, step s x = .ok t → CursorKept electra s t) {items : List α}
    {s t : BeaconState preset fork} (computed : items.foldlM step s = .ok t) :
    CursorKept electra s t :=
  foldlM_ok_rel (CursorKept electra) (fun _ => rfl) CursorKept.trans keeps computed

private theorem cursorKept_initiateValidatorExit {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) : CursorKept electra s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · rfl
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

private theorem cursorKept_initiateReserveExit {electra : .pectra ≤ fork} {forkEpoch : Epoch}
    {s : BeaconState preset fork} {index : ValidatorIndex} {result : BeaconState preset fork × Bool}
    (ok : liftAccessor (PqDeposits.initiateReserveExit forkEpoch s index) = .ok result) :
    CursorKept electra s result.1 := by
  have computed := liftAccessor_ok.mp ok
  unfold PqDeposits.initiateReserveExit at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, set, rfl⟩ := computed
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    rw [← computed]
    rfl

private theorem cursorKept_liftInitiateValidatorExit {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex}
    (ok : liftAccessor (initiateValidatorExit config s index) = .ok t) : CursorKept electra s t :=
  cursorKept_initiateValidatorExit (liftAccessor_ok.mp ok)

private theorem cursorKept_requestPartialWithdrawal {electra electra' : .pectra ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {validator : Validator}
    {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra' index validator amount owed = .ok t) :
    CursorKept electra s t := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
  obtain ⟨_, _, _, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := ok
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    rfl
  · cases ok
    rfl

private theorem cursorKept_processWithdrawalRequest {electra electra' : .pectra ≤ fork}
    {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra' request = .ok t) :
    CursorKept electra s t := by
  unfold processWithdrawalRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; rfl)
    | exact cursorKept_requestPartialWithdrawal ok
    | exact cursorKept_liftInitiateValidatorExit ok
    | (obtain rfl := Except.ok.inj ok
       exact cursorKept_initiateReserveExit (by assumption))

private theorem cursorKept_processVoluntaryExitRequest {electra : .pectra ≤ fork}
    {pq : .pq ≤ fork} {s t : BeaconState preset fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t) : CursorKept electra s t := by
  unfold processVoluntaryExitRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; rfl)
    | exact cursorKept_liftInitiateValidatorExit ok
    | (obtain rfl := Except.ok.inj ok
       exact cursorKept_initiateReserveExit (by assumption))

private theorem cursorKept_processValidatorPreregistrationRequest {electra : .pectra ≤ fork}
    {pq : .pq ≤ fork} {s t : BeaconState preset fork} {request : ValidatorPreregistrationRequest}
    (ok : processValidatorPreregistrationRequest s pq request = .ok t) :
    CursorKept electra s t := by
  unfold processValidatorPreregistrationRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; rfl)

private theorem cursorKept_processBuilderDepositRequest {electra : .pectra ≤ fork}
    {gloas : .glamsterdam ≤ fork} {s t : BeaconState preset fork}
    {request : BuilderDepositRequest}
    (ok : processBuilderDepositRequest config checks s gloas request = .ok t) :
    CursorKept electra s t := by
  unfold processBuilderDepositRequest addBuilderToRegistry at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; rfl)

private theorem cursorKept_processBuilderExitRequest {electra : .pectra ≤ fork}
    {gloas : .glamsterdam ≤ fork} {s t : BeaconState preset fork} {request : BuilderExitRequest}
    (ok : processBuilderExitRequest config s gloas request = .ok t) : CursorKept electra s t := by
  rcases processBuilderExitRequest_cases ok with rfl | ⟨_, _, _, _, _, exited⟩
  · rfl
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    rfl

private theorem cursorKept_slashValidator {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) : CursorKept electra s t := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have exited : CursorKept electra s run.exited := cursorKept_initiateValidatorExit run.exitedOk
  have step {a b : BeaconState preset fork} {i : ValidatorIndex} {x : Gwei}
      (set : ∃ balance, a.setBalance i balance = .ok b) : CursorKept electra a b := by
    obtain ⟨_, set⟩ := set
    obtain ⟨_, rfl⟩ := setBalance_ok set
    rfl
  have marked : CursorKept electra run.exited run.marked := by
    obtain ⟨_, set⟩ := setValidator_ok run.markedOk
    rw [set]
    rfl
  have lowered := step (x := 0) (decreaseBalance_ok run.loweredOk)
  have raised := step (x := 0) (increaseBalance_ok run.raisedOk)
  have last := step (x := 0) (increaseBalance_ok run.lastOk)
  have result : CursorKept electra run.last t := by
    rw [done, run.result_writes]
    rfl
  exact exited.trans (marked.trans ((lowered.trans (raised.trans last)).trans result))

private theorem cursorKept_processAttestation {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {parentSlot : Slot} {attestation : Attestation preset fork}
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    CursorKept electra s t := by
  rw [processAttestation_of_altair (Nat.le_trans (by decide) electra)] at ok
  obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes ok
  obtain ⟨_, set⟩ := increaseBalance_ok raisedOk
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rw [written]
  unfold CursorKept setEpochParticipation
  split <;> rfl

private theorem cursorKept_processDepositRequest {electra electra' : .pectra ≤ fork}
    {s t : BeaconState preset fork} {request : DepositRequest}
    (ok : processDepositRequest s electra' request = .ok t) : CursorKept electra s t := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
  rfl

private theorem cursorKept_processBlockExecution {electra : .pectra ≤ fork}
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    CursorKept electra s t :=
  processBlockExecution_of_writes (CursorKept electra) rfl CursorKept.trans
    (fun withdrawn => processWithdrawals_of (CursorKept electra) rfl
      (fun _ applied => applyExpectedWithdrawals_of_setters (CursorKept electra) (fun _ => rfl)
        CursorKept.trans (fun withdrawn => by rw [applyWithdrawal_eq withdrawn]; rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) applied) withdrawn)
    (fun _ _ => rfl) ok

/-! ## A consolidation request books at most once -/

/-- The charge of one consolidation booking, for any source and any accepted churn rate.

A request books only when the churn rate is above `MIN_ACTIVATION_BALANCE`.

Its amount is an effective balance, below `2^64`. -/
def requestCharge (preset : Preset) : Nat :=
  bookingCharge (2 ^ 64 - 1) (preset.MIN_ACTIVATION_BALANCE.toNat + 1)

/-- A consolidation request keeps the end of the queue, or books once.

The booking lands at most `requestCharge` past the later of the queue end and the first epoch. -/
theorem consolidationCharged_processConsolidationRequest {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (requestCharge preset)
      s t := by
  rcases consolidationRequest_cases ok with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, source, _, _, accepted, queued⟩
  · exact (ConsolidationCharged.refl _ _).mono (Nat.le_refl _) (Nat.zero_le _)
  · refine (ConsolidationCharged.of_eq ?_).mono (Nat.le_refl _) (Nat.zero_le _)
    obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
    obtain ⟨_, set⟩ := setValidator_ok run.switchedOk
    rw [SwitchToCompoundingValidatorRun.result, queued, set]
    rfl
  obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
  obtain ⟨rate, rateOk, above⟩ := accepted.churn
  have sameRate : run.churn.perEpochChurn = rate := by
    have := run.churn.perEpochChurnOk
    rw [rateOk] at this
    exact (Except.ok.inj this).symm
  have firstValue := (computeActivationExitEpoch_ok_iff.mp run.churn.firstEpochOk).2
  have charged := churnQueue_le_charge run.churn.placed
  have later := (churnQueue_spend run.churn.placed).1
  -- The request writes the booked epoch as the end of the queue.
  have booked : run.result.earliestConsolidationEpoch electra = run.churn.epoch := by
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    rw [ConsolidationRun.result, written]
    rfl
  -- The amount is below `2^64`, and the rate is above `MIN_ACTIVATION_BALANCE`.
  have share : source.effectiveBalance.toNat / run.churn.perEpochChurn.toNat ≤
      (2 ^ 64 - 1) / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) := by
    have amount := source.effectiveBalance.toNat_lt
    have rateLow := UInt64.lt_iff_toNat_lt.mp above
    rw [← sameRate] at rateLow
    exact Nat.div_le_div (by omega) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · unfold EarliestLe
    rw [booked, UInt64.le_iff_toNat_le]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
    omega
  · rw [booked]
    rw [UInt64.toNat_max] at charged
    unfold requestCharge bookingCharge
    unfold bookingCharge at charged
    omega

/-- Consolidation requests in turn book at most once each, against the first epoch of their input.

Each request keeps the slot, so each one reads the same first epoch. -/
theorem consolidationCharged_foldlM {electra : .pectra ≤ fork} :
    ∀ {requests : List ConsolidationRequest} {s t : BeaconState preset fork},
      requests.foldlM (processConsolidationRequest config · electra ·) s = .ok t →
      ConsolidationCharged electra
        ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (requests.length * requestCharge preset) s t
  | [], _, _, ok => by
    cases ok
    exact (ConsolidationCharged.refl _ _).mono (Nat.le_refl _) (Nat.zero_le _)
  | request :: rest, s, t, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, first, later⟩ := ok
    have epoch : getCurrentEpoch m = getCurrentEpoch s := by
      unfold getCurrentEpoch
      rw [(frame_processConsolidationRequest first).slot]
    have tail := consolidationCharged_foldlM later
    rw [epoch] at tail
    have := (consolidationCharged_processConsolidationRequest first).trans tail
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (rest.length * _)]
    exact this

/-- The most that one block can charge the end of the queue.

At most `MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD` requests run, and each books at most once. -/
def blockCharge (preset : Preset) : Nat :=
  preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * requestCharge preset

/-- From Gloas, the parent payload settles a payment, runs the deposit and withdrawal requests,
then the consolidation requests, and nothing after them moves the end of the queue. -/
private theorem applyParentExecutionPayload_parts {gloas : .glamsterdam ≤ fork}
    {s t : BeaconState preset fork} {requests : ExecutionRequests preset fork}
    (ok : applyParentExecutionPayload config checks s gloas requests = .ok t) :
    ∃ settled deposited withdrawn consolidated,
      settleParentPayment s gloas = .ok settled ∧
      requests.deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
      requests.withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
          .ok withdrawn ∧
      requests.consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
          .ok consolidated ∧
      requests.consolidations.data.size ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat ∧
      CursorKept (Nat.le_trans (by decide) gloas) consolidated t := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  unfold applyParentExecutionPayload at ok
  simp only [bind_ok_iff, checkCount, ensure_ok_iff] at ok
  obtain ⟨_, _, _, counted, _, _, _, _, _, _, settled, paid, requested, ran, bits, _, rest⟩ := ok
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  unfold processParentRequests at ran
  simp only [bind_ok_iff, ← Array.foldlM_toList] at ran
  obtain ⟨deposited, depositsOk, withdrawn, withdrawalsOk, consolidated, consolidationsOk,
    builders, buildersOk, builderExits, exitsOk, ran⟩ := ran
  refine ⟨settled, deposited, withdrawn, consolidated, paid, depositsOk, withdrawalsOk,
    consolidationsOk, counted, ?_⟩
  have afterKept : CursorKept electra consolidated requested := by
    refine (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processBuilderDepositRequest ok)
      buildersOk).trans ((CursorKept.foldlM
        (fun _ _ _ ok => cursorKept_processBuilderExitRequest ok) exitsOk).trans ?_)
    split at ran
    · simp only [bind_ok_iff] at ran
      obtain ⟨_, registeredOk, exitedOk⟩ := ran
      exact (CursorKept.foldlM
        (fun _ _ _ ok => cursorKept_processValidatorPreregistrationRequest ok) registeredOk).trans
        (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processVoluntaryExitRequest ok) exitedOk)
    · unfold processParentPqRegistrations at ran
      split at ran
      · simp only [bind_ok_iff, ← Array.foldlM_toList] at ran
        obtain ⟨_, validatorsOk, buildersOk⟩ := ran
        refine CursorKept.trans (CursorKept.foldlM (fun _ _ _ ok => ?_) validatorsOk)
          (CursorKept.foldlM (fun _ _ _ ok => ?_) buildersOk)
        · unfold processValidatorPqRegistrationRequest at ok
          simp only [bind, Except.bind, pure, Except.pure] at ok
          repeat' split at ok
          all_goals first | (cases ok; done) | (cases ok; rfl)
        · unfold processBuilderPqRegistrationRequest at ok
          simp only [bind, Except.bind, pure, Except.pure] at ok
          repeat' split at ok
          all_goals first | (cases ok; done) | (cases ok; rfl)
      · cases ran
        rfl
  exact afterKept.trans (s := consolidated) (rfl : CursorKept electra requested _)

/-- From Gloas, the parent payload keeps the end of the queue and the epoch up to its
consolidation requests. -/
private theorem parentFront {gloas : .glamsterdam ≤ fork} {s settled deposited withdrawn :
    BeaconState preset fork} {requests : ExecutionRequests preset fork}
    (paid : settleParentPayment s gloas = .ok settled)
    (depositsOk : requests.deposits.data.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited)
    (withdrawalsOk : requests.withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
        .ok withdrawn) :
    CursorKept (Nat.le_trans (by decide) gloas) s withdrawn ∧
      getCurrentEpoch withdrawn = getCurrentEpoch s := by
  have settledKept : CursorKept (Nat.le_trans (by decide) gloas) s settled := by
    rw [settleParentPayment_eq paid]
    rfl
  refine ⟨settledKept.trans
    ((CursorKept.foldlM (fun _ _ _ ok => cursorKept_processDepositRequest ok) depositsOk).trans
      (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processWithdrawalRequest ok) withdrawalsOk)),
    ?_⟩
  unfold getCurrentEpoch
  rw [((Frame.foldlM (fun _ _ _ ok => (frame_processDepositRequest ok).toFrame)
    depositsOk).trans (Frame.foldlM (fun _ _ _ ok => (frame_processWithdrawalRequest ok).toFrame)
    withdrawalsOk)).slot, (frame_settleParentPayment paid).slot]

/-- From Gloas, the requests of a full parent charge at most `blockCharge`. -/
private theorem consolidationCharged_applyParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {s t : BeaconState preset fork} {requests : ExecutionRequests preset fork}
    (ok : applyParentExecutionPayload config checks s gloas requests = .ok t) :
    ConsolidationCharged (Nat.le_trans (by decide) gloas)
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockCharge preset)
      s t := by
  obtain ⟨_, _, withdrawn, _, paid, depositsOk, withdrawalsOk, consolidationsOk, counted, back⟩ :=
    applyParentExecutionPayload_parts ok
  obtain ⟨front, epoch⟩ := parentFront paid depositsOk withdrawalsOk
  have booked := consolidationCharged_foldlM (config := config) consolidationsOk
  rw [epoch] at booked
  have total := ((ConsolidationCharged.of_kept front).trans booked).trans
    (ConsolidationCharged.of_kept back)
  refine total.mono (Nat.le_refl _) ?_
  rw [Array.length_toList]
  unfold blockCharge
  have := Nat.mul_le_mul_right (requestCharge preset) counted
  omega

/-! ## A block from Electra -/

private theorem cursorKept_addValidatorToRegistry {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32}
    {amount : Gwei} (computed : addValidatorToRegistry s pubkey credentials amount = .ok t) :
    CursorKept electra s t := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, bind_ok_iff, liftAccessor_ok,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    rfl
  · split at computed <;> cases computed
    rfl

private theorem cursorKept_processDeposit {electra : .pectra ≤ fork} {before : fork < .hegota}
    {s t : BeaconState preset fork} {deposit : Deposit}
    (computed : processDeposit config checks before s deposit = .ok t) :
    CursorKept electra s t := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine CursorKept.trans (m := { s with eth1DepositIndex := fun _ => next }) rfl ?_
  unfold applyDeposit at applied
  split at applied
  · unfold applyDepositElectra at applied
    split at applied
    · simp only [bind_ok_iff] at applied
      obtain ⟨_, _, applied⟩ := applied
      split at applied
      · simp only [bind_ok_iff, liftAccessor_ok] at applied
        obtain ⟨_, added, pushed⟩ := applied
        obtain ⟨_, rfl⟩ := addPendingDeposit_eq pushed
        exact (cursorKept_addValidatorToRegistry added).trans rfl
      · cases applied
        rfl
    · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp applied)
      rfl
  · rename_i early
    exact absurd electra early

/-- From Gloas, a block runs its parent payload first, and no later step moves the end of the
queue. -/
private theorem processBlock_parent_split (gloas : .glamsterdam ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    ∃ parented, (parented = s ∨ applyParentExecutionPayload config checks s gloas
        (block.body.parentExecutionRequests gloas) = .ok parented) ∧
      CursorKept (Nat.le_trans (by decide) gloas) parented t := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨input, last, started, operatedOk, _, synced⟩ := processBlock_operationsInput computed
  obtain ⟨parented, headed, executed, revealed, paidOk, headerOk, executionOk, randaoOk,
    eth1Ok⟩ := started
  simp only [bellatrix, gloas, ↓reduceDIte] at executionOk paidOk
  refine ⟨parented, ?_, ?_⟩
  · rcases processParentExecutionPayload_cases paidOk with same | applied
    · exact .inl same
    · exact .inr applied
  have tail : CursorKept electra last t := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      rfl
    · cases synced
      rfl
  have header : CursorKept electra parented headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    rfl
  have execution : CursorKept electra headed executed :=
    cursorKept_processBlockExecution executionOk
  have randao : CursorKept electra executed revealed := by
    obtain ⟨_, rfl⟩ := processRandao_eq randaoOk
    rfl
  have eth1 : CursorKept electra revealed input := by
    split at eth1Ok
    · have rest := (processEth1Data_eq eth1Ok).2.2
      have same :=
        congrArg (fun x : BeaconState preset fork => x.earliestConsolidationEpoch electra) rest
      exact same
    · cases eth1Ok
      rfl
  have operations : CursorKept electra input last := by
    unfold processOperations at operatedOk
    simp only [gloas, ↓reduceDIte] at operatedOk
    obtain ⟨run, rfl⟩ := processOperationsGloas_steps operatedOk
    rw [run.result_eq_changed]
    exact (CursorKept.foldlM (fun _ _ _ ok => cursorKept_slashValidator
        (slashValidator_of_processProposerSlashing ok)) run.proposerSlashedOk).trans <|
      (CursorKept.foldlM (fun _ _ _ ok => foldlM_slashIfSlashable_rel (CursorKept electra)
        (fun _ => rfl) CursorKept.trans (fun _ _ slashed => cursorKept_slashValidator slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) run.attesterSlashedOk).trans <|
      (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processAttestation ok)
        run.attestedOk).trans <|
      (CursorKept.foldlM (fun _ _ _ ok => cursorKept_initiateValidatorExit
        (processVoluntaryExit_initiates ok)) run.exitedOk).trans <|
      CursorKept.foldlM (fun _ _ _ ok => by
        rw [processBlsToExecutionChange_frame ok]; rfl) run.changedOk
  exact header.trans (execution.trans (randao.trans (eth1.trans (operations.trans tail))))

/-- From Electra, a block charges the end of the queue at most `blockCharge`, past the later of its
old value and the first epoch of the block.

The first epoch is the current epoch plus one plus `MAX_SEED_LOOKAHEAD`.

Only consolidation requests move the end of the queue: before Gloas those of the block, from Gloas
those of a full parent. -/
theorem consolidationCharged_processBlock (electra : .pectra ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockCharge preset)
      s t := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨input, last, started, operatedOk, _, synced⟩ := processBlock_operationsInput computed
  obtain ⟨parented, headed, executed, revealed, paidOk, headerOk, executionOk, randaoOk,
    eth1Ok⟩ := started
  simp only [bellatrix, ↓reduceDIte] at executionOk
  -- The sync aggregate writes only balances.
  have tail : CursorKept electra last t := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      rfl
    · cases synced
      rfl
  have header : CursorKept electra parented headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    rfl
  have execution : CursorKept electra headed executed :=
    cursorKept_processBlockExecution executionOk
  have randao : CursorKept electra executed revealed := by
    obtain ⟨_, rfl⟩ := processRandao_eq randaoOk
    rfl
  have eth1 : CursorKept electra revealed input := by
    split at eth1Ok
    · have rest := (processEth1Data_eq eth1Ok).2.2
      have same :=
        congrArg (fun x : BeaconState preset fork => x.earliestConsolidationEpoch electra) rest
      exact same
    · cases eth1Ok
      rfl
  have slashings {a b : BeaconState preset fork} {items : List (ProposerSlashing fork)}
      (ok : items.foldlM (processProposerSlashing config checks) a = .ok b) :
      CursorKept electra a b :=
    CursorKept.foldlM (fun _ _ _ ok => cursorKept_slashValidator
      (slashValidator_of_processProposerSlashing ok)) ok
  have attesters {a b : BeaconState preset fork} {items : List (AttesterSlashing preset fork)}
      (ok : items.foldlM (processAttesterSlashing config checks) a = .ok b) :
      CursorKept electra a b :=
    CursorKept.foldlM (fun _ _ _ ok => foldlM_slashIfSlashable_rel (CursorKept electra)
      (fun _ => rfl) CursorKept.trans (fun _ _ slashed => cursorKept_slashValidator slashed)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) ok
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the parent payload is the only step that can book.
    obtain ⟨paid, parent, rest⟩ := processBlock_parent_split gloas computed
    have charged : ConsolidationCharged electra
        ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockCharge preset)
        s paid := by
      rcases parent with rfl | applied
      · exact (ConsolidationCharged.refl _ _).mono (Nat.le_refl _) (Nat.zero_le _)
      · exact consolidationCharged_applyParentExecutionPayload applied
    simpa only [Nat.add_zero] using charged.trans (ConsolidationCharged.of_kept rest)
  -- Before Gloas no parent payload runs, and the block's own requests come last.
  simp only [gloas, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at paidOk
  subst paidOk
  have early : fork < .glamsterdam := Nat.lt_of_not_le gloas
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  unfold processOperations at operatedOk
  simp only [gloas, ↓reduceDIte, bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList]
    at operatedOk
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := operatedOk
  have changes : CursorKept electra exited changed := by
    unfold processBlsToExecutionChanges at changesOk
    split at changesOk
    · rw [← Array.foldlM_toList] at changesOk
      exact CursorKept.foldlM (fun _ _ _ ok => by
        rw [processBlsToExecutionChange_frame ok]; rfl) changesOk
    · simp only [pure, Except.pure, Except.ok.injEq] at changesOk
      subst changesOk
      rfl
  have head : CursorKept electra s changed :=
    header.trans <| execution.trans <| randao.trans <| eth1.trans <|
      (slashings proposersOk).trans <| (attesters attestersOk).trans <|
      (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processAttestation ok) attestedOk).trans <|
      (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processDeposit ok) depositedOk).trans <|
      (CursorKept.foldlM (fun _ _ _ ok => cursorKept_initiateValidatorExit
        (processVoluntaryExit_initiates ok)) exitsOk).trans changes
  have headEpoch : getCurrentEpoch changed = getCurrentEpoch s := by
    have eth1Frame : Frame revealed input := by
      simp only [before, ↓reduceDIte] at eth1Ok
      exact (frame_processEth1Data eth1Ok).toFrame
    have changesFrame : Frame exited changed := by
      unfold processBlsToExecutionChanges at changesOk
      split at changesOk
      · rw [← Array.foldlM_toList] at changesOk
        exact Frame.foldlM (fun _ _ _ ok => (frame_processBlsToExecutionChange ok).toFrame)
          changesOk
      · simp only [pure, Except.pure, Except.ok.injEq] at changesOk
        subst changesOk
        exact Frame.refl _
    have frame : Frame s changed :=
      (frame_processBlockHeader headerOk).toFrame.trans <|
      (frame_processBlockExecution executionOk).toFrame.trans <|
      (frame_processRandao randaoOk).toFrame.trans <| eth1Frame.trans <|
      (Frame.foldlM (fun _ _ _ ok => (frame_processProposerSlashing ok).toFrame)
        proposersOk).trans <|
      (Frame.foldlM (fun _ _ _ ok => (frame_processAttesterSlashing ok).toFrame)
        attestersOk).trans <|
      (Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) attestedOk).trans <|
      (Frame.foldlM (fun _ _ _ ok => (frame_processDeposit ok).toFrame) depositedOk).trans <|
      (Frame.foldlM (fun _ _ _ ok => (frame_processVoluntaryExit ok).toFrame) exitsOk).trans
        changesFrame
    unfold getCurrentEpoch
    rw [frame.slot]
  have requests : ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockCharge preset)
      changed last := by
    split at requestsOk
    · rename_i during
      simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at requestsOk
      obtain ⟨deposited, depositsOk, withdrawn, withdrawalsOk, consolidationsOk⟩ := requestsOk
      have front : CursorKept electra changed withdrawn :=
        (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processDepositRequest ok)
          depositsOk).trans
          (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processWithdrawalRequest ok)
            withdrawalsOk)
      have frontEpoch : getCurrentEpoch withdrawn = getCurrentEpoch changed := by
        unfold getCurrentEpoch
        rw [((Frame.foldlM (fun _ _ _ ok => (frame_processDepositRequest ok).toFrame)
          depositsOk).trans (Frame.foldlM
            (fun _ _ _ ok => (frame_processWithdrawalRequest ok).toFrame) withdrawalsOk)).slot]
      have booked := consolidationCharged_foldlM (config := config) consolidationsOk
      rw [frontEpoch, headEpoch] at booked
      have counted := ((block.body.executionRequests ⟨during, early⟩).consolidations.bound early)
      refine ((ConsolidationCharged.of_kept front).trans booked).mono (Nat.le_refl _) ?_
      rw [Array.length_toList]
      unfold blockCharge
      have := Nat.mul_le_mul_right (requestCharge preset) counted
      omega
    · rename_i late
      exact absurd electra late
  have whole := ((ConsolidationCharged.of_kept head).trans requests).trans (.of_kept tail)
  simpa only [Nat.zero_add, Nat.add_zero] using whole

/-- From PQ, a block never moves the end of the consolidation queue back. -/
theorem earliestLe_processBlock (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    EarliestLe (Nat.le_trans (by decide) pq) s t :=
  (consolidationCharged_processBlock (Nat.le_trans (by decide) pq) computed).1

/-! ## A PQ run

A run reads the per-epoch bound as a hypothesis, in the form `EpochCharged`.

Lane C of workbench#2 owns that bound; the run bound composes it with the block bound. -/

/-- The per-epoch interface: from Electra, an epoch charges the end of the queue at most `charge`.

The first epoch is that of the state before the epoch, plus one plus `MAX_SEED_LOOKAHEAD`.

Lane C's `processEpoch_consolidation_charged` states it with `epochConsolidationCharge`. -/
def EpochCharged (preset : Preset) (config : Config) (checks : SignatureChecks) (charge : Nat) :
    Prop :=
  ∀ {fork : Base.Fork} (electra : .pectra ≤ fork) {s t : BeaconState preset fork},
    processEpoch config checks s = .ok t →
    ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) charge s t

/-- The budget-indexed per-epoch interface: the charge holds for an epoch whose input has a sum
of effective balances at most the budget.

Lane C's `epochConsolidationChargeAt budget` is such a charge. -/
def EpochChargedAt (preset : Preset) (config : Config) (checks : SignatureChecks)
    (budget charge : Nat) : Prop :=
  ∀ {fork : Base.Fork} (electra : .pectra ≤ fork) {s t : BeaconState preset fork},
    effectiveBalanceSum s ≤ budget → processEpoch config checks s = .ok t →
    ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) charge s t

/-- A budget-free charge holds at every budget. -/
theorem EpochCharged.at {charge : Nat} (law : EpochCharged preset config checks charge)
    (budget : Nat) : EpochChargedAt preset config checks budget charge :=
  fun electra _ _ _ computed => law electra computed

/-- Lane C's budget-indexed bound, stated on numbers, gives the budget-indexed interface. -/
theorem EpochChargedAt.of_bound {budget charge : Nat}
    (bound : ∀ {fork : Base.Fork} (electra : .pectra ≤ fork) {s t : BeaconState preset fork},
      effectiveBalanceSum s ≤ budget → processEpoch config checks s = .ok t →
      s.earliestConsolidationEpoch electra ≤ t.earliestConsolidationEpoch electra ∧
        (t.earliestConsolidationEpoch electra).toNat ≤
          max (s.earliestConsolidationEpoch electra).toNat
            ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) + charge) :
    EpochChargedAt preset config checks budget charge :=
  fun electra _ _ budgeted computed => bound electra budgeted computed

/-- The end of the consolidation queue of a forked state, as a number; zero before Electra. -/
def queueEnd (x : ForkedBeaconState preset) : Nat :=
  if electra : .pectra ≤ x.fork then (x.state.earliestConsolidationEpoch electra).toNat else 0

/-- The current epoch of a forked state, as a number. -/
def epochOf (x : ForkedBeaconState preset) : Nat := (getCurrentEpoch x.state).toNat

/-- The number of block steps of a run. -/
def Run.blocks {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre (.slot _) => pre.blocks
  | _, .snoc pre (.block ..) => pre.blocks + 1

/-- Between two PQ states, the end of the queue does not move back, and its ceiling grows by
`perBlock` per block and `epochCharge` per elapsed epoch.

The first epoch is that of the later state. The block charge defaults to the invariant-free
`blockCharge`. -/
structure RunCharged (epochCharge blocks : Nat) (x y : ForkedBeaconState preset)
    (perBlock : Nat := blockCharge preset) : Prop where
  pq : .pq ≤ y.fork
  epochs : epochOf x ≤ epochOf y
  le : queueEnd x ≤ queueEnd y
  upper : queueEnd y ≤ max (queueEnd x) (epochOf y + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
    blocks * perBlock + epochCharge * (epochOf y - epochOf x)

theorem RunCharged.refl {epochCharge perBlock : Nat} {x : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) : RunCharged epochCharge 0 x x perBlock :=
  ⟨pq, Nat.le_refl _, Nat.le_refl _, by simp only [Nat.sub_self, Nat.mul_zero]; omega⟩

theorem RunCharged.trans {epochCharge perBlock one two : Nat} {x y z : ForkedBeaconState preset}
    (head : RunCharged epochCharge one x y perBlock)
    (tail : RunCharged epochCharge two y z perBlock) :
    RunCharged epochCharge (one + two) x z perBlock := by
  refine ⟨tail.pq, Nat.le_trans head.epochs tail.epochs, Nat.le_trans head.le tail.le, ?_⟩
  have epochs : epochCharge * (epochOf z - epochOf x) =
      epochCharge * (epochOf y - epochOf x) + epochCharge * (epochOf z - epochOf y) := by
    rw [← Nat.mul_add]
    congr 1
    have := head.epochs
    have := tail.epochs
    omega
  have := head.upper
  have := tail.upper
  have := head.epochs
  have := tail.epochs
  rw [Nat.add_mul, epochs]
  omega

private theorem queueEnd_of_pq {fork : Base.Fork} (pq : .pq ≤ fork) (s : BeaconState preset fork) :
    queueEnd ⟨fork, s⟩ = (s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat := by
  unfold queueEnd
  dsimp only
  split
  · rfl
  · rename_i early
    exact absurd (Nat.le_trans (by decide) pq) early

/-- No fork follows PQ, so no upgrade is ever due at PQ. -/
private theorem upgradeDue_of_pq {x : ForkedBeaconState preset} (pq : .pq ≤ x.fork) :
    upgradeDue config x = false := by
  obtain ⟨fork, s⟩ := x
  dsimp only at pq
  cases fork <;> first
    | exact absurd pq (by decide)
    | simp [upgradeDue, Config.nextFork]

/-- The epoch of the next slot: one more when that slot starts an epoch, the same or more otherwise.
-/
private theorem epoch_next {slot next per : UInt64} (nextOk : addChecked slot 1 = .ok next) :
    (slot / per).toNat ≤ (next / per).toNat ∧
      (next % per = 0 → (next / per).toNat = (slot / per).toNat + 1) := by
  have value := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_div] at *
  rw [value]
  refine ⟨Nat.div_le_div_right (Nat.le_succ _), fun start => ?_⟩
  have zero := congrArg UInt64.toNat start
  rw [UInt64.toNat_mod, value] at zero
  exact Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero zero)

/-- From Electra, a slot charges the end of the queue at most `epochCharge` per elapsed epoch,
before any upgrade. -/
private theorem advanceSlot_charged {budget epochCharge : Nat}
    (law : EpochChargedAt preset config checks budget epochCharge) (electra : .pectra ≤ fork)
    {s a : BeaconState preset fork} (budgeted : effectiveBalanceSum s ≤ budget)
    (ok : advanceSlot config checks s = .ok a) :
    (getCurrentEpoch s).toNat ≤ (getCurrentEpoch a).toNat ∧
      (s.earliestConsolidationEpoch electra).toNat ≤ (a.earliestConsolidationEpoch electra).toNat ∧
      (a.earliestConsolidationEpoch electra).toNat ≤
        max (s.earliestConsolidationEpoch electra).toNat
          ((getCurrentEpoch a).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        epochCharge * ((getCurrentEpoch a).toNat - (getCurrentEpoch s).toNat) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have epochs := epoch_next (per := preset.SLOTS_PER_EPOCH) run.nextOk
  -- Caching the slot keeps the registry, so the epoch input has the budget of the slot input.
  have inputBudget : effectiveBalanceSum run.cached ≤ budget := by
    rw [cached]; exact budgeted
  have before :
      s.earliestConsolidationEpoch electra = run.cached.earliestConsolidationEpoch electra := by
    rw [cached]
  have epochBefore : (getCurrentEpoch s).toNat = (s.slot / preset.SLOTS_PER_EPOCH).toNat := rfl
  have epochAfter :
      (getCurrentEpoch run.result).toNat = (run.next / preset.SLOTS_PER_EPOCH).toNat := rfl
  have result : run.result.earliestConsolidationEpoch electra =
      run.epoched.earliestConsolidationEpoch electra := rfl
  rw [epochBefore, epochAfter, result, before]
  refine ⟨epochs.1, ?_, ?_⟩
  · obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact UInt64.le_iff_toNat_le.mp (law electra inputBudget crossed).1
    · rw [same]
  · obtain ⟨start, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · -- The epoch reads the first epoch of the slot before, and the epoch moves on by one.
      have first : (getCurrentEpoch run.cached).toNat = (s.slot / preset.SLOTS_PER_EPOCH).toNat :=
        by rw [cached]; rfl
      have charged := (law electra inputBudget crossed).2
      rw [first] at charged
      rw [epochs.2 start, Nat.add_sub_cancel_left, Nat.mul_one]
      omega
    · rw [same]
      omega

/-- From PQ, a slot from a state within the budget charges the end of the queue at most
`epochCharge` per elapsed epoch. -/
theorem runCharged_advanceSlotAcrossAt {budget epochCharge : Nat}
    (law : EpochChargedAt preset config checks budget epochCharge)
    {x y : ForkedBeaconState preset} (pq : .pq ≤ x.fork)
    (budgeted : effectiveBalanceSum x.state ≤ budget)
    (ok : advanceSlotAcross config checks x = .ok y) {perBlock : Nat} :
    RunCharged epochCharge 0 x y perBlock := by
  obtain ⟨fork, s⟩ := x
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  dsimp only at pq advanced advancedOk upgraded
  rw [processUpgrades_of_not_due (upgradeDue_of_pq (x := ⟨fork, advanced⟩) pq)] at upgraded
  cases upgraded
  obtain ⟨epochs, low, high⟩ :=
    advanceSlot_charged law (Nat.le_trans (by decide) pq) budgeted advancedOk
  refine ⟨pq, epochs, ?_, ?_⟩ <;> rw [queueEnd_of_pq pq, queueEnd_of_pq pq]
  · exact low
  · unfold epochOf
    rw [Nat.zero_mul, Nat.add_zero]
    exact high

/-- From PQ, a slot charges the end of the queue at most `epochCharge` per elapsed epoch. -/
theorem runCharged_advanceSlotAcross {epochCharge : Nat}
    (law : EpochCharged preset config checks epochCharge) {x y : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) (ok : advanceSlotAcross config checks x = .ok y) {perBlock : Nat} :
    RunCharged epochCharge 0 x y perBlock :=
  runCharged_advanceSlotAcrossAt (law.at _) pq (Nat.le_refl _) ok

/-- The upgrade from Heze to PQ carries the end of the consolidation queue and the slot. -/
theorem upgradeToPq_earliestConsolidationEpoch {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) ∧
      post.slot = pre.slot := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨_, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq]
      at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

/-- The slot that crosses from Heze to PQ: the run bound starts at the first PQ state.

Its queue end is at most the later of the Heze queue end and the first epoch, plus the charge of
the Heze epoch that the slot may run. -/
theorem runCharged_crossing {epochCharge : Nat}
    (law : EpochCharged preset config checks epochCharge) {s : BeaconState preset .hegota}
    {y : ForkedBeaconState preset} (ok : advanceSlotAcross config checks ⟨.hegota, s⟩ = .ok y)
    (pq : .pq ≤ y.fork) {perBlock : Nat} : RunCharged epochCharge 0 ⟨.hegota, s⟩ y perBlock := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  dsimp only at advanced advancedOk upgraded
  obtain ⟨epochs, low, high⟩ :=
    advanceSlot_charged (law.at (effectiveBalanceSum s)) (by decide) (Nat.le_refl _) advancedOk
  rw [processUpgrades] at upgraded
  split at upgraded
  · obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp upgraded
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
    obtain ⟨post, postOk, rfl⟩ := nextOk
    rw [processUpgrades_of_not_due (upgradeDue_of_pq (x := ⟨.pq, post⟩) (Nat.le_refl _))] at rest
    cases rest
    obtain ⟨carried, slot⟩ := upgradeToPq_earliestConsolidationEpoch postOk
    have epoch : getCurrentEpoch post = getCurrentEpoch advanced := by
      unfold getCurrentEpoch; rw [slot]
    have after : queueEnd ⟨.pq, post⟩ = (post.earliestConsolidationEpoch (by decide)).toNat :=
      queueEnd_of_pq (Nat.le_refl _) post
    have before : queueEnd ⟨.hegota, s⟩ = (s.earliestConsolidationEpoch (by decide)).toNat :=
      rfl
    refine ⟨pq, ?_, ?_, ?_⟩
    · unfold epochOf; dsimp only; rw [epoch]; exact epochs
    · rw [after, before, carried]
      exact low
    · rw [after, before, carried]
      unfold epochOf; dsimp only
      rw [epoch, Nat.zero_mul, Nat.add_zero]
      exact high
  · cases upgraded
    dsimp only at pq
    exact absurd pq (by decide)

/-- The per-block interface: from PQ, a block whose input satisfies `P` charges the end of the
queue at most `perBlock`, past the later of its old value and the block's first epoch. -/
def BlockChargedAt (preset : Preset) (config : Config) (checks : SignatureChecks)
    (P : ∀ {fork : Base.Fork}, BeaconState preset fork → Prop) (perBlock : Nat) : Prop :=
  ∀ {fork : Base.Fork} (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}, P s →
    processBlock config checks engine s block = .ok t →
    ConsolidationCharged (Nat.le_trans (by decide) pq)
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) perBlock s t

/-- The invariant-free block charge holds for every block input. -/
theorem blockChargedAt_blockCharge :
    BlockChargedAt preset config checks (fun _ => True) (blockCharge preset) :=
  fun pq _ _ _ _ _ computed => consolidationCharged_processBlock (Nat.le_trans (by decide) pq)
    computed

/-- From PQ, a block step whose input satisfies `P` charges the end of the queue at most
`perBlock`. -/
theorem runCharged_blockBy {epochCharge perBlock : Nat}
    {P : ∀ {fork : Base.Fork}, BeaconState preset fork → Prop}
    (blockLaw : BlockChargedAt preset config checks P perBlock) {fork : Base.Fork}
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} (pq : .pq ≤ fork) (held : P s)
    (ok : applySignedBlock config checks engine s signed true = .ok t) :
    RunCharged epochCharge 1 ⟨fork, s⟩ ⟨fork, t⟩ perBlock := by
  simp only [applySignedBlock, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, processed, processedOk, _, _, rfl⟩ := ok
  have charged := blockLaw pq held processedOk
  have epoch : epochOf ⟨fork, processed⟩ = epochOf ⟨fork, s⟩ := by
    unfold epochOf getCurrentEpoch
    rw [processBlock_slot processedOk]
  refine ⟨pq, Nat.le_of_eq epoch.symm, ?_, ?_⟩ <;> rw [queueEnd_of_pq pq, queueEnd_of_pq pq]
  · exact UInt64.le_iff_toNat_le.mp charged.1
  · have bound := charged.2
    rw [epoch]
    show _ ≤ max _ ((getCurrentEpoch s).toNat + 1 + _) + 1 * perBlock +
      epochCharge * ((getCurrentEpoch s).toNat - (getCurrentEpoch s).toNat)
    rw [Nat.sub_self, Nat.mul_zero, Nat.one_mul, Nat.add_zero]
    exact bound

/-- From PQ, a block step charges the end of the queue at most `blockCharge`. -/
theorem runCharged_block {epochCharge : Nat} {fork : Base.Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    (pq : .pq ≤ fork) (ok : applySignedBlock config checks engine s signed true = .ok t) :
    RunCharged epochCharge 1 ⟨fork, s⟩ ⟨fork, t⟩ := by
  simp only [applySignedBlock, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, processed, processedOk, _, _, rfl⟩ := ok
  have charged := consolidationCharged_processBlock (Nat.le_trans (by decide) pq) processedOk
  have epoch : epochOf ⟨fork, processed⟩ = epochOf ⟨fork, s⟩ := by
    unfold epochOf getCurrentEpoch
    rw [processBlock_slot processedOk]
  refine ⟨pq, Nat.le_of_eq epoch.symm, ?_, ?_⟩ <;> rw [queueEnd_of_pq pq, queueEnd_of_pq pq]
  · exact UInt64.le_iff_toNat_le.mp charged.1
  · have bound := charged.2
    rw [epoch]
    show _ ≤ max _ ((getCurrentEpoch s).toNat + 1 + _) + 1 * blockCharge preset +
      epochCharge * ((getCurrentEpoch s).toNat - (getCurrentEpoch s).toNat)
    rw [Nat.sub_self, Nat.mul_zero, Nat.one_mul, Nat.add_zero]
    exact bound

/-- From a PQ state, a run charges the end of the queue at most `blockCharge` per block and
`epochCharge` per elapsed epoch, past the later of its first value and the last first epoch. -/
theorem Run.runCharged {epochCharge : Nat} (law : EpochCharged preset config checks epochCharge)
    {x : ForkedBeaconState preset} (pq : .pq ≤ x.fork) :
    {y : ForkedBeaconState preset} → (run : Run config checks x y) →
      RunCharged epochCharge run.blocks x y
  | _, .nil => .refl pq
  | _, .snoc pre (.slot ok) => by
    have head := Run.runCharged law pq pre
    simpa [Run.blocks] using head.trans (runCharged_advanceSlotAcross law head.pq ok)
  | _, .snoc pre (.block _ _ _ ok) => by
    have head := Run.runCharged law pq pre
    simpa [Run.blocks] using head.trans (runCharged_block head.pq ok)

/-- Each slot of a run starts from a state whose sum of effective balances is at most the budget.

The epoch that a slot may run reads that sum on the same registry. The bounded run producer
(`RunBounded`) gives it at each state of the run. -/
def Run.budgeted (budget : Nat) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Prop
  | _, .nil => True
  | _, .snoc (middle := m) pre (.slot _) =>
    pre.budgeted budget ∧ effectiveBalanceSum m.state ≤ budget
  | _, .snoc pre (.block ..) => pre.budgeted budget

/-- From a PQ state, a run whose slots start within the budget charges the end of the queue at
most `blockCharge` per block and the budget-indexed epoch charge per elapsed epoch. -/
theorem Run.runChargedAt {budget epochCharge : Nat}
    (law : EpochChargedAt preset config checks budget epochCharge)
    {x : ForkedBeaconState preset} (pq : .pq ≤ x.fork) :
    {y : ForkedBeaconState preset} → (run : Run config checks x y) → run.budgeted budget →
      RunCharged epochCharge run.blocks x y
  | _, .nil, _ => .refl pq
  | _, .snoc pre (.slot ok), both => by
    obtain ⟨inputs, budgeted⟩ : pre.budgeted budget ∧ _ := both
    have head := Run.runChargedAt law pq pre inputs
    simpa [Run.blocks] using head.trans (runCharged_advanceSlotAcrossAt law head.pq budgeted ok)
  | _, .snoc pre (.block _ _ _ ok), inputs => by
    have head := Run.runChargedAt law pq pre inputs
    simpa [Run.blocks] using head.trans (runCharged_block head.pq ok)

/-- Each block of a run starts from a state that satisfies `P`. -/
def Run.blockInputs (P : ∀ {fork : Base.Fork}, BeaconState preset fork → Prop)
    {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Prop
  | _, .nil => True
  | _, .snoc pre (.slot _) => pre.blockInputs P
  | _, .snoc (middle := m) pre (.block ..) => pre.blockInputs P ∧ P m.state

/-- From a PQ state, a run charges the end of the queue at most `perBlock` per block whose input
satisfies `P`, and the budget-indexed epoch charge per elapsed epoch. -/
theorem Run.runChargedBy {budget epochCharge perBlock : Nat}
    {P : ∀ {fork : Base.Fork}, BeaconState preset fork → Prop}
    (law : EpochChargedAt preset config checks budget epochCharge)
    (blockLaw : BlockChargedAt preset config checks P perBlock)
    {x : ForkedBeaconState preset} (pq : .pq ≤ x.fork) :
    {y : ForkedBeaconState preset} → (run : Run config checks x y) → run.budgeted budget →
      run.blockInputs P → RunCharged epochCharge run.blocks x y perBlock
  | _, .nil, _, _ => .refl pq
  | _, .snoc pre (.slot ok), both, blocks => by
    obtain ⟨inputs, budgeted⟩ : pre.budgeted budget ∧ _ := both
    have head := Run.runChargedBy law blockLaw pq pre inputs blocks
    simpa [Run.blocks] using head.trans (runCharged_advanceSlotAcrossAt law head.pq budgeted ok)
  | _, .snoc pre (.block _ _ _ ok), inputs, both => by
    obtain ⟨blocks, held⟩ : pre.blockInputs P ∧ _ := both
    have head := Run.runChargedBy law blockLaw pq pre inputs blocks
    simpa [Run.blocks] using head.trans (runCharged_blockBy blockLaw head.pq held ok)

/-! ## The ceiling below `FAR_FUTURE_EPOCH` -/

/-- The ceiling of a run: the later of the first queue end and the last first epoch, plus the
charges. The block charge defaults to the invariant-free `blockCharge`. -/
def runCeiling (epochCharge blocks : Nat) (x y : ForkedBeaconState preset)
    (perBlock : Nat := blockCharge preset) : Nat :=
  max (queueEnd x) (epochOf y + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
    blocks * perBlock + epochCharge * (epochOf y - epochOf x)

/-- A PQ run whose ceiling is a number strictly below `FAR_FUTURE_EPOCH` ends with a queue end
below it.

The ceiling must be strictly below FAR: a ceiling equal to FAR allows a booking that lands on FAR.
-/
theorem Run.earliestConsolidationEpoch_ne_far {epochCharge : Nat}
    (law : EpochCharged preset config checks epochCharge) {fork : Base.Fork}
    {a : ForkedBeaconState preset} {b : BeaconState preset fork} (pqa : .pq ≤ a.fork)
    (pq : .pq ≤ fork) (run : Run config checks a ⟨fork, b⟩)
    (below : runCeiling epochCharge run.blocks a ⟨fork, b⟩ < FAR_FUTURE_EPOCH.toNat) :
    (b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat ≤
        runCeiling epochCharge run.blocks a ⟨fork, b⟩ ∧
      b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH := by
  have upper := (Run.runCharged law pqa run).upper
  rw [queueEnd_of_pq pq] at upper
  refine ⟨upper, fun far => ?_⟩
  rw [far] at upper
  unfold runCeiling at below
  omega

/-- The ceiling over a horizon of epochs from the anchor, with the next epoch reserved.

It covers each state of a run within the horizon, and the epoch that state runs next. -/
def horizonCeiling (epochCharge horizon blocks : Nat) (x : ForkedBeaconState preset) : Nat :=
  max (queueEnd x) (epochOf x + horizon + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
    blocks * blockCharge preset + epochCharge * horizon

/-- Within a horizon from a PQ anchor, the queue end of a run's last state and of the epoch it runs
next are both at most `horizonCeiling`.

The horizon counts the elapsed epochs plus the next one: `elapsed + 1 ≤ horizon`. -/
theorem Run.horizon {epochCharge horizon : Nat}
    (law : EpochCharged preset config checks epochCharge) {fork : Base.Fork}
    {a : ForkedBeaconState preset} {b : BeaconState preset fork} (pqa : .pq ≤ a.fork)
    (pq : .pq ≤ fork) (run : Run config checks a ⟨fork, b⟩)
    (within : epochOf ⟨fork, b⟩ - epochOf a + 1 ≤ horizon) :
    (b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat ≤
        horizonCeiling epochCharge horizon run.blocks a ∧
      ∀ t, processEpoch config checks b = .ok t →
        (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat ≤
          horizonCeiling epochCharge horizon run.blocks a := by
  have charged := Run.runCharged law pqa run
  have upper := charged.upper
  have epochs := charged.epochs
  rw [queueEnd_of_pq pq] at upper
  have elapsed : epochCharge * (epochOf ⟨fork, b⟩ - epochOf a) + epochCharge ≤
      epochCharge * horizon := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have reach : epochCharge * (epochOf ⟨fork, b⟩ - epochOf a) ≤ epochCharge * horizon :=
    Nat.mul_le_mul_left _ (by omega)
  unfold horizonCeiling
  refine ⟨by omega, fun t next => ?_⟩
  have step := (law (Nat.le_trans (by decide) pq) next).2
  change _ ≤ max _ (epochOf ⟨fork, b⟩ + 1 + _) + _ at step
  omega

/-- A horizon ceiling strictly below FAR keeps both queue ends below FAR. -/
theorem Run.horizon_ne_far {epochCharge horizon : Nat}
    (law : EpochCharged preset config checks epochCharge) {fork : Base.Fork}
    {a : ForkedBeaconState preset} {b : BeaconState preset fork} (pqa : .pq ≤ a.fork)
    (pq : .pq ≤ fork) (run : Run config checks a ⟨fork, b⟩)
    (within : epochOf ⟨fork, b⟩ - epochOf a + 1 ≤ horizon)
    (below : horizonCeiling epochCharge horizon run.blocks a < FAR_FUTURE_EPOCH.toNat) :
    b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH ∧
      ∀ t, processEpoch config checks b = .ok t →
        t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨now, next⟩ := Run.horizon law pqa pq run within
  refine ⟨fun far => ?_, fun t computed far => ?_⟩
  · rw [far] at now; omega
  · have := next t computed; rw [far] at this; omega

/-- The budget-indexed form of `Run.earliestConsolidationEpoch_ne_far`. -/
theorem Run.earliestConsolidationEpoch_ne_farAt {budget epochCharge : Nat}
    (law : EpochChargedAt preset config checks budget epochCharge) {fork : Base.Fork}
    {a : ForkedBeaconState preset} {b : BeaconState preset fork} (pqa : .pq ≤ a.fork)
    (pq : .pq ≤ fork) (run : Run config checks a ⟨fork, b⟩) (inputs : run.budgeted budget)
    (below : runCeiling epochCharge run.blocks a ⟨fork, b⟩ < FAR_FUTURE_EPOCH.toNat) :
    (b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat ≤
        runCeiling epochCharge run.blocks a ⟨fork, b⟩ ∧
      b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH := by
  have upper := (Run.runChargedAt law pqa run inputs).upper
  rw [queueEnd_of_pq pq] at upper
  refine ⟨upper, fun far => ?_⟩
  rw [far] at upper
  unfold runCeiling at below
  omega

/-- The form of `Run.earliestConsolidationEpoch_ne_farAt` with a block charge from a block law. -/
theorem Run.earliestConsolidationEpoch_ne_farBy {budget epochCharge perBlock : Nat}
    {P : ∀ {fork : Base.Fork}, BeaconState preset fork → Prop}
    (law : EpochChargedAt preset config checks budget epochCharge)
    (blockLaw : BlockChargedAt preset config checks P perBlock) {fork : Base.Fork}
    {a : ForkedBeaconState preset} {b : BeaconState preset fork} (pqa : .pq ≤ a.fork)
    (pq : .pq ≤ fork) (run : Run config checks a ⟨fork, b⟩) (inputs : run.budgeted budget)
    (blocks : run.blockInputs P)
    (below : runCeiling epochCharge run.blocks a ⟨fork, b⟩ perBlock < FAR_FUTURE_EPOCH.toNat) :
    (b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat ≤
        runCeiling epochCharge run.blocks a ⟨fork, b⟩ perBlock ∧
      b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH := by
  have upper := (Run.runChargedBy law blockLaw pqa run inputs blocks).upper
  rw [queueEnd_of_pq pq] at upper
  refine ⟨upper, fun far => ?_⟩
  rw [far] at upper
  unfold runCeiling at below
  omega

/-- The budget-indexed form of `Run.horizon`. The next epoch runs from `b`, which must also be
within the budget. -/
theorem Run.horizonAt {budget epochCharge horizon : Nat}
    (law : EpochChargedAt preset config checks budget epochCharge) {fork : Base.Fork}
    {a : ForkedBeaconState preset} {b : BeaconState preset fork} (pqa : .pq ≤ a.fork)
    (pq : .pq ≤ fork) (run : Run config checks a ⟨fork, b⟩) (inputs : run.budgeted budget)
    (now : effectiveBalanceSum b ≤ budget)
    (within : epochOf ⟨fork, b⟩ - epochOf a + 1 ≤ horizon) :
    (b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat ≤
        horizonCeiling epochCharge horizon run.blocks a ∧
      ∀ t, processEpoch config checks b = .ok t →
        (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat ≤
          horizonCeiling epochCharge horizon run.blocks a := by
  have charged := Run.runChargedAt law pqa run inputs
  have upper := charged.upper
  have epochs := charged.epochs
  rw [queueEnd_of_pq pq] at upper
  have elapsed : epochCharge * (epochOf ⟨fork, b⟩ - epochOf a) + epochCharge ≤
      epochCharge * horizon := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have reach : epochCharge * (epochOf ⟨fork, b⟩ - epochOf a) ≤ epochCharge * horizon :=
    Nat.mul_le_mul_left _ (by omega)
  unfold horizonCeiling
  refine ⟨by omega, fun t next => ?_⟩
  have step := (law (Nat.le_trans (by decide) pq) now next).2
  change _ ≤ max _ (epochOf ⟨fork, b⟩ + 1 + _) + _ at step
  omega

/-- Lane C's per-epoch bound, stated on numbers, gives the per-epoch interface. -/
theorem EpochCharged.of_bound {charge : Nat}
    (bound : ∀ {fork : Base.Fork} (electra : .pectra ≤ fork) {s t : BeaconState preset fork},
      processEpoch config checks s = .ok t →
      s.earliestConsolidationEpoch electra ≤ t.earliestConsolidationEpoch electra ∧
        (t.earliestConsolidationEpoch electra).toNat ≤
          max (s.earliestConsolidationEpoch electra).toNat
            ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) + charge) :
    EpochCharged preset config checks charge :=
  fun electra _ _ computed => bound electra computed

/-! ## Controls: an anchor one booking below `FAR_FUTURE_EPOCH` -/

/-- One booking from a queue end one below FAR lands exactly on FAR.

The queue end is `2^64 - 2`, no churn is left, and the amount is one epoch of churn. -/
theorem churnQueue_onto_far {first : UInt64} (early : first.toNat ≤ 2 ^ 64 - 2) :
    churnQueue (FAR_FUTURE_EPOCH - 1) first (2 ^ 35) 0 (2 ^ 35) = .ok (FAR_FUTURE_EPOCH, 0) := by
  have later : max (FAR_FUTURE_EPOCH - 1) first = FAR_FUTURE_EPOCH - 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_max]
    have far : (FAR_FUTURE_EPOCH - 1).toNat = 2 ^ 64 - 2 := rfl
    rw [far]
    omega
  simp only [churnQueue, later]
  rfl

/-- Control, on an arbitrary PQ state: an anchor whose queue end is one booking below FAR lets a
single deposit or refill booking land on FAR.

The state is arbitrary but for its queue end, `2^64 - 2`, its churn left, zero, and a current epoch
whose first epoch is below FAR.

The booking's amount and rate are one epoch of churn, `2^35`, above `MIN_ACTIVATION_BALANCE`. -/
theorem moveToActiveValidator_onto_far {s : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {v : Validator} {forkEpoch : Epoch}
    (anchor : s.earliestConsolidationEpoch electra = FAR_FUTURE_EPOCH - 1)
    (empty : s.consolidationBalanceToConsume electra = 0)
    (early : (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ 2 ^ 64 - 2)
    (found : getValidator s index = .ok v) :
    ∃ t, PqDeposits.moveToActiveValidator (2 ^ 35) s electra index (2 ^ 35) forkEpoch =
        .ok (t, FAR_FUTURE_EPOCH) ∧ t.earliestConsolidationEpoch electra = FAR_FUTURE_EPOCH := by
  obtain ⟨first, firstOk⟩ : ∃ first,
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok first := by
    refine ⟨⟨⟨(getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat, by omega⟩⟩, ?_⟩
    rw [computeActivationExitEpoch_ok_iff]
    exact ⟨by omega, rfl⟩
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have queued := churnQueue_onto_far (first := first) (by omega)
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  let booked : BeaconState preset fork := { s with
    earliestConsolidationEpoch := fun _ => FAR_FUTURE_EPOCH
    consolidationBalanceToConsume := fun _ => 0 }
  have read : getValidator booked index = .ok v :=
    (getValidator_of_validators_eq rfl index).trans found
  refine ⟨booked.putValidator index.toNat inside { v with
    activationEpoch := FAR_FUTURE_EPOCH
    activationEligibilityEpoch :=
      if PqDeposits.replaced v then forkEpoch else v.activationEligibilityEpoch }, ?_, rfl⟩
  simp only [PqDeposits.moveToActiveValidator, liftArith, firstOk, anchor, empty, queued,
    bind, Except.bind, Except.mapError, pure, Except.pure]
  change (do
      let entrant ← getValidator booked index
      let entered ← booked.setValidator index { entrant with
        activationEpoch := FAR_FUTURE_EPOCH
        activationEligibilityEpoch :=
          if PqDeposits.replaced entrant then forkEpoch else entrant.activationEligibilityEpoch }
      pure (entered, FAR_FUTURE_EPOCH) : Except AccessorError _) = _
  rw [read]
  simp only [bind, Except.bind, setValidator_eq_setValidatorAt, BeaconState.setValidatorAt,
    show index.toNat < booked.validators.data.size from inside, ↓reduceDIte, pure, Except.pure]

/-- Separation: the horizon premise excludes every anchor one booking below FAR.

An anchor whose queue end is `2^64 - 2` has a horizon ceiling of at least FAR, once one epoch with
a positive charge is reserved, so `Run.horizon_ne_far` cannot apply to it.

`moveToActiveValidator_onto_far` shows that such an anchor can book onto FAR. -/
theorem horizonCeiling_far_of_anchor {epochCharge horizon blocks : Nat}
    {a : ForkedBeaconState preset} (anchor : queueEnd a = FAR_FUTURE_EPOCH.toNat - 1)
    (charged : 1 ≤ epochCharge) (reserved : 1 ≤ horizon) :
    FAR_FUTURE_EPOCH.toNat ≤ horizonCeiling epochCharge horizon blocks a := by
  have := Nat.mul_le_mul charged reserved
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  unfold horizonCeiling
  omega

end EthLib.Consensus
