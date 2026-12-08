module

public import EthLib.Consensus.Proofs.Transition.ConsolidationMono
-- The block proof reads the private cursor frames of the uncapped block charge.
import all EthLib.Consensus.Proofs.Transition.ConsolidationMono
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.Operations
import Batteries.Data.UInt

/-!
# Proofs: the block charge under capped effective balances

From PQ a block books only through the consolidation requests of its parent payload.

Each request books the effective balance of its source, so capped effective balances cap the
booking.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## The capped charges -/

/-- The largest effective balance from Electra, for either kind of credentials. -/
def ebCap (preset : Preset) : Nat :=
  max preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat preset.MIN_ACTIVATION_BALANCE.toNat

/-- The charge of one consolidation booking whose source has an effective balance of at most
`ebCap`. -/
def requestChargeAt (preset : Preset) : Nat :=
  bookingCharge (ebCap preset) (preset.MIN_ACTIVATION_BALANCE.toNat + 1)

/-- The most that one PQ block can charge the end of the queue, under capped effective balances. -/
def blockChargeAt (preset : Preset) : Nat :=
  preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * requestChargeAt preset

/-- Every effective balance of the state is at most the cap. -/
def SourcesCapped (cap : Nat) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ cap

/-- From Electra, the capped effective-balance law caps every effective balance at `ebCap`. -/
theorem sourcesCapped_of_capped (electra : .pectra ≤ fork) {s : BeaconState preset fork}
    (capped : EffectiveBalancesCapped s) : SourcesCapped (ebCap preset) s := by
  intro v member
  have bound := UInt64.le_iff_toNat_le.mp (capped v member)
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance at bound
  rw [ite_eq_left_iff.mpr (fun no => absurd electra no)] at bound
  unfold ebCap
  split at bound <;> omega

/-! ## Steps that keep every effective balance -/

/-- Each validator after the step has the effective balance of some validator before it. -/
private def EbKept (s t : BeaconState preset fork) : Prop :=
  ∀ v ∈ t.validators.data, ∃ w ∈ s.validators.data, v.effectiveBalance = w.effectiveBalance

private theorem EbKept.refl (s : BeaconState preset fork) : EbKept s s :=
  fun v member => ⟨v, member, rfl⟩

private theorem EbKept.trans {s m t : BeaconState preset fork} (one : EbKept s m)
    (two : EbKept m t) : EbKept s t := by
  intro v member
  obtain ⟨w, inner, same⟩ := two v member
  obtain ⟨u, outer, same'⟩ := one w inner
  exact ⟨u, outer, same.trans same'⟩

private theorem EbKept.of_validators {s t : BeaconState preset fork}
    (same : t.validators = s.validators) : EbKept s t := by
  intro v member
  rw [same] at member
  exact ⟨v, member, rfl⟩

private theorem EbKept.capped {cap : Nat} {s t : BeaconState preset fork} (kept : EbKept s t)
    (held : SourcesCapped cap s) : SourcesCapped cap t := by
  intro v member
  obtain ⟨w, inner, same⟩ := kept v member
  rw [same]
  exact held w inner

private theorem EbKept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x t, step s x = .ok t → EbKept s t) {items : List α}
    {s t : BeaconState preset fork} (computed : items.foldlM step s = .ok t) : EbKept s t :=
  foldlM_ok_rel EbKept EbKept.refl EbKept.trans keeps computed

/-- Writing a validator with the effective balance of the one it replaces keeps every effective
balance. -/
private theorem EbKept.setValidator {s t : BeaconState preset fork} {index : ValidatorIndex}
    {old new : Validator} (found : getValidator s index = .ok old)
    (set : s.setValidator index new = .ok t) (same : new.effectiveBalance = old.effectiveBalance) :
    EbKept s t := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have oldAt : s.validators.data[index.toNat]? = some old := getValidator_eq_ok_iff.mp found
  intro v member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with kept | rfl
  · exact ⟨v, kept, rfl⟩
  · exact ⟨old, Array.mem_of_getElem? oldAt, same⟩

private theorem ebKept_initiateValidatorExit {s t : BeaconState preset fork}
    {index : ValidatorIndex} (ok : initiateValidatorExit config s index = .ok t) : EbKept s t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact .refl _
  obtain ⟨_, _, queuedEq⟩ := exitQueue_eq queue
  have read : getValidator queued index = .ok v := by rw [queuedEq]; exact found
  exact (EbKept.of_validators (by rw [queuedEq])).trans (.setValidator read set rfl)

private theorem ebKept_initiateReserveExit {forkEpoch : Epoch} {s : BeaconState preset fork}
    {index : ValidatorIndex} {result : BeaconState preset fork × Bool}
    (ok : liftAccessor (PqDeposits.initiateReserveExit forkEpoch s index) = .ok result) :
    EbKept s result.1 := by
  have computed := liftAccessor_ok.mp ok
  unfold PqDeposits.initiateReserveExit at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, set, rfl⟩ := computed
    exact .setValidator found set rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    rw [← computed]
    exact .refl _

private theorem ebKept_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {validator : Validator}
    {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index validator amount owed = .ok t) :
    EbKept s t := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
  obtain ⟨_, _, _, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := ok
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact .of_validators rfl
  · cases ok
    exact .refl _

private theorem ebKept_processWithdrawalRequest {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : EbKept s t := by
  unfold processWithdrawalRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact .refl _)
    | exact ebKept_requestPartialWithdrawal ok
    | exact ebKept_initiateValidatorExit (liftAccessor_ok.mp ok)
    | (obtain rfl := Except.ok.inj ok
       exact ebKept_initiateReserveExit (by assumption))

private theorem ebKept_processDepositRequest {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) : EbKept s t := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
  exact .of_validators rfl

/-- A consolidation request keeps every effective balance: it switches credentials, queues an
excess balance, or sets exit epochs. -/
private theorem ebKept_processConsolidationRequest {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) : EbKept s t := by
  rcases consolidationRequest_cases ok with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, source, _, _, accepted, queued⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
    have last : EbKept run.switched run.result := by
      rw [SwitchToCompoundingValidatorRun.result, queued]
      exact .of_validators rfl
    exact (EbKept.setValidator run.validatorOk run.switchedOk rfl).trans last
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have found : getValidator run.churn.result.1 _ = .ok source :=
      getValidator_eq_ok_iff.mpr (by exact accepted.sourceAt)
    exact (EbKept.of_validators rfl : EbKept s run.churn.result.1).trans <|
      (EbKept.setValidator found run.writtenOk rfl).trans (.of_validators rfl)

/-! ## The capped charge of a request, of the parent requests and of a PQ block -/

/-- A consolidation request from a state with capped effective balances books at most
`bookingCharge cap (M + 1)`. -/
theorem consolidationCharged_processConsolidationRequest_capped {cap : Nat}
    {electra : .pectra ≤ fork} {s t : BeaconState preset fork} {request : ConsolidationRequest}
    (capped : SourcesCapped cap s)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    ConsolidationCharged electra
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
      (bookingCharge cap (preset.MIN_ACTIVATION_BALANCE.toNat + 1)) s t := by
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
  have booked : run.result.earliestConsolidationEpoch electra = run.churn.epoch := by
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    rw [ConsolidationRun.result, written]
    rfl
  -- The source is a validator of the state, so its effective balance is at most the cap.
  have share : source.effectiveBalance.toNat / run.churn.perEpochChurn.toNat ≤
      cap / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) := by
    have amount := capped source (Array.mem_of_getElem? accepted.sourceAt)
    have rateLow := UInt64.lt_iff_toNat_lt.mp above
    rw [← sameRate] at rateLow
    exact Nat.div_le_div amount (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · unfold EarliestLe
    rw [booked, UInt64.le_iff_toNat_le]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
    omega
  · rw [booked]
    rw [UInt64.toNat_max] at charged
    unfold bookingCharge
    unfold bookingCharge at charged
    omega

/-- Consolidation requests from a capped state book at most once each, at the capped charge. -/
theorem consolidationCharged_foldlM_capped {cap : Nat} {electra : .pectra ≤ fork} :
    ∀ {requests : List ConsolidationRequest} {s t : BeaconState preset fork},
      SourcesCapped cap s →
      requests.foldlM (processConsolidationRequest config · electra ·) s = .ok t →
      ConsolidationCharged electra
        ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (requests.length * bookingCharge cap (preset.MIN_ACTIVATION_BALANCE.toNat + 1)) s t
  | [], _, _, _, ok => by
    cases ok
    exact (ConsolidationCharged.refl _ _).mono (Nat.le_refl _) (Nat.zero_le _)
  | request :: rest, s, t, capped, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, first, later⟩ := ok
    have epoch : getCurrentEpoch m = getCurrentEpoch s := by
      unfold getCurrentEpoch
      rw [(frame_processConsolidationRequest first).slot]
    have keptCap := (ebKept_processConsolidationRequest first).capped capped
    have tail := consolidationCharged_foldlM_capped keptCap later
    rw [epoch] at tail
    have := (consolidationCharged_processConsolidationRequest_capped capped first).trans tail
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (rest.length * _)]
    exact this

/-- From Gloas, the requests of a full parent from a state with effective balances at most
`ebCap` charge at most `blockChargeAt`.

The settlement, the deposit requests and the withdrawal requests keep every effective balance. -/
theorem consolidationCharged_applyParentExecutionPayload_capped {gloas : .glamsterdam ≤ fork}
    {s t : BeaconState preset fork} {requests : ExecutionRequests preset fork}
    (capped : SourcesCapped (ebCap preset) s)
    (ok : applyParentExecutionPayload config checks s gloas requests = .ok t) :
    ConsolidationCharged (Nat.le_trans (by decide) gloas)
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockChargeAt preset)
      s t := by
  obtain ⟨settled, _, withdrawn, _, paid, depositsOk, withdrawalsOk, consolidationsOk, counted,
    back⟩ := applyParentExecutionPayload_parts ok
  obtain ⟨front, epoch⟩ := parentFront paid depositsOk withdrawalsOk
  have settledKept : EbKept s settled := by
    rw [settleParentPayment_eq paid]
    exact .of_validators rfl
  have keptCap : SourcesCapped (ebCap preset) withdrawn :=
    (settledKept.trans ((EbKept.foldlM (fun _ _ _ ok => ebKept_processDepositRequest ok)
      depositsOk).trans (EbKept.foldlM (fun _ _ _ ok => ebKept_processWithdrawalRequest ok)
      withdrawalsOk))).capped capped
  have booked := consolidationCharged_foldlM_capped (config := config) keptCap consolidationsOk
  rw [epoch] at booked
  have total := ((ConsolidationCharged.of_kept front).trans booked).trans
    (ConsolidationCharged.of_kept back)
  refine total.mono (Nat.le_refl _) ?_
  rw [Array.length_toList]
  unfold blockChargeAt requestChargeAt
  have := Nat.mul_le_mul_right
    (bookingCharge (ebCap preset) (preset.MIN_ACTIVATION_BALANCE.toNat + 1)) counted
  omega

/-- From PQ, a block from a state with capped effective balances charges the end of the queue at
most `blockChargeAt`. -/
theorem consolidationCharged_processBlock_capped (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (capped : EffectiveBalancesCapped s)
    (computed : processBlock config checks engine s block = .ok t) :
    ConsolidationCharged (Nat.le_trans (by decide) pq)
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockChargeAt preset)
      s t := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨paid, parent, rest⟩ := processBlock_parent_split gloas computed
  have charged : ConsolidationCharged (Nat.le_trans (by decide) pq)
      ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) (blockChargeAt preset)
      s paid := by
    rcases parent with rfl | applied
    · exact (ConsolidationCharged.refl _ _).mono (Nat.le_refl _) (Nat.zero_le _)
    · exact consolidationCharged_applyParentExecutionPayload_capped
        (sourcesCapped_of_capped (Nat.le_trans (by decide) pq) capped) applied
  simpa only [Nat.add_zero] using charged.trans (ConsolidationCharged.of_kept rest)

/-- The capped instance of the per-block interface: under the capped effective-balance law at the
block input, a PQ block charges at most `blockChargeAt`. -/
theorem blockChargedAt_capped :
    BlockChargedAt preset config checks EffectiveBalancesCapped (blockChargeAt preset) :=
  fun pq _ _ _ _ capped computed => consolidationCharged_processBlock_capped pq capped computed

/-- On mainnet the capped block charge is 128 epochs. -/
theorem blockChargeAt_mainnet : blockChargeAt Preset.mainnet = 128 := by decide

end EthLib.Consensus
