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
import Batteries.Data.UInt

/-!
# Proofs: a block keeps the end of the consolidation queue from moving back

From PQ the end of the consolidation queue, `earliestConsolidationEpoch`, is also the booking of a
deposit or a refill.

`EligibilityAssigned` shows that an epoch and a slot never move it back.

This module shows the same for a block, and bounds how far a block can move it on.

Each booking charges at most its amount over its own churn rate, plus one epoch.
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

/-- From Gloas, the requests of a full parent charge at most `blockCharge`. -/
private theorem consolidationCharged_applyParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {s t : BeaconState preset fork} {requests : ExecutionRequests preset fork}
    (ok : applyParentExecutionPayload config checks s gloas requests = .ok t) :
    ConsolidationCharged (Nat.le_trans (by decide) gloas)
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockCharge preset)
      s t := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  unfold applyParentExecutionPayload at ok
  simp only [bind_ok_iff, checkCount, ensure_ok_iff] at ok
  obtain ⟨_, _, _, counted, _, _, _, _, _, _, settled, paid, requested, ran, bits, _, rest⟩ := ok
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  have settledKept : CursorKept electra s settled := by
    rw [settleParentPayment_eq paid]
    rfl
  have settledEpoch : getCurrentEpoch settled = getCurrentEpoch s := by
    unfold getCurrentEpoch
    rw [(frame_settleParentPayment paid).slot]
  unfold processParentRequests at ran
  simp only [bind_ok_iff, ← Array.foldlM_toList] at ran
  obtain ⟨deposited, depositsOk, withdrawn, withdrawalsOk, consolidated, consolidationsOk,
    builders, buildersOk, builderExits, exitsOk, ran⟩ := ran
  have depositsKept : CursorKept electra settled withdrawn :=
    (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processDepositRequest ok) depositsOk).trans
      (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processWithdrawalRequest ok) withdrawalsOk)
  have depositsEpoch : getCurrentEpoch withdrawn = getCurrentEpoch settled := by
    unfold getCurrentEpoch
    rw [((Frame.foldlM (fun _ _ _ ok => (frame_processDepositRequest ok).toFrame)
      depositsOk).trans (Frame.foldlM (fun _ _ _ ok => (frame_processWithdrawalRequest ok).toFrame)
      withdrawalsOk)).slot]
  have booked := consolidationCharged_foldlM (config := config) consolidationsOk
  rw [depositsEpoch, settledEpoch] at booked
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
  have front : ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) 0 s withdrawn :=
    .of_kept (settledKept.trans depositsKept)
  have back : ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) 0 consolidated _ :=
    .of_kept (afterKept.trans (s := consolidated) (rfl : CursorKept electra requested _))
  have total := (front.trans booked).trans back
  refine total.mono (Nat.le_refl _) ?_
  rw [Array.length_toList]
  unfold blockCharge
  have := Nat.mul_le_mul_right (requestCharge preset) counted
  omega

/-! ## A PQ block -/

/-- From PQ, a block charges the end of the queue at most `blockCharge`, past the later of its old
value and the first epoch of the block.

The first epoch is the current epoch plus one plus `MAX_SEED_LOOKAHEAD`.

Only the consolidation requests of a full parent move the end of the queue. -/
theorem consolidationCharged_processBlock (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    ConsolidationCharged (Nat.le_trans (by decide) pq)
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockCharge preset)
      s t := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  have noSync : ¬ (.altair ≤ fork ∧ fork < .pq) := fun ⟨_, early⟩ => Nat.not_lt_of_ge pq early
  obtain ⟨input, last, started, operatedOk, _, synced⟩ := processBlock_operationsInput computed
  obtain ⟨parented, headed, executed, revealed, paidOk, headerOk, executionOk, randaoOk,
    eth1Ok⟩ := started
  simp only [gloas, ↓reduceDIte] at paidOk
  simp only [bellatrix, ↓reduceDIte] at executionOk
  simp only [late, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at eth1Ok
  simp only [noSync, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
  subst eth1Ok synced
  -- The parent payload is the only step that can book.
  have parent : ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockCharge preset)
      s parented := by
    rcases processParentExecutionPayload_cases paidOk with rfl | applied
    · exact (ConsolidationCharged.refl _ _).mono (Nat.le_refl _) (Nat.zero_le _)
    · exact consolidationCharged_applyParentExecutionPayload applied
  have header : CursorKept electra parented headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    rfl
  have execution : CursorKept electra headed executed :=
    cursorKept_processBlockExecution executionOk
  have randao : CursorKept electra executed revealed := by
    obtain ⟨_, rfl⟩ := processRandao_eq randaoOk
    rfl
  have operations : CursorKept electra revealed last := by
    unfold processOperations at operatedOk
    simp only [gloas, ↓reduceDIte] at operatedOk
    obtain ⟨run, rfl⟩ := processOperationsGloas_steps operatedOk
    rw [run.result_eq_changed]
    exact (CursorKept.foldlM (fun _ _ _ ok => cursorKept_slashValidator
      (slashValidator_of_processProposerSlashing ok)) run.proposerSlashedOk).trans <|
      (CursorKept.foldlM (fun _ _ _ ok => foldlM_slashIfSlashable_rel (CursorKept electra)
        (fun _ => rfl) CursorKept.trans (fun _ _ slashed => cursorKept_slashValidator slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) run.attesterSlashedOk).trans <|
      (CursorKept.foldlM (fun _ _ _ ok => cursorKept_processAttestation ok) run.attestedOk).trans <|
      (CursorKept.foldlM (fun _ _ _ ok => cursorKept_initiateValidatorExit
        (processVoluntaryExit_initiates ok)) run.exitedOk).trans <|
      CursorKept.foldlM (fun _ _ _ ok => by
        rw [processBlsToExecutionChange_frame ok]; rfl) run.changedOk
  have rest : ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) 0 parented last :=
    .of_kept (header.trans (execution.trans (randao.trans operations)))
  exact parent.trans rest

/-- From PQ, a block never moves the end of the consolidation queue back. -/
theorem earliestLe_processBlock (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    EarliestLe (Nat.le_trans (by decide) pq) s t :=
  (consolidationCharged_processBlock pq computed).1

end EthLib.Consensus
