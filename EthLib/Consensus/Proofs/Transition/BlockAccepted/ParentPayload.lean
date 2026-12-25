module

public import EthLib.Consensus.Proofs.Transition.BlockAccepted.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseRun
import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.Totality.RunBounds
public import EthLib.Consensus.Proofs.Transition.WithdrawalsPass
-- The proofs use the private rise of the three lists across a parent payload.
import all EthLib.Consensus.Proofs.Transition.Totality.RunBounds
-- The proofs use the private queue of the payment of the parent.
import all EthLib.Consensus.Proofs.Transition.WithdrawalsPass

/-!
# Proofs: the parent payload of a block from Gloas succeeds, then its withdrawals

A block that builds on the payload of its parent carries the requests of that payload.

Its bid must commit to their root, and each checked sum of the requests must fit.

The withdrawals of the block then succeed too, whatever the requests were.

The withdrawal and consolidation requests are an assumption of `ParentRequestsPass`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

section Payload

variable {fork : Base.Fork}

/-- The parent payload that a block names, and the requests that it carries for it.

An empty parent takes no request, and the bid builds on the latest block hash.

A full parent takes the requests whose root its bid holds.

At Heze the root of a parent from before the fork is that of the Gloas form of its requests. -/
structure ValidParent (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (body : BeaconBlockBody preset fork) : Prop where
  /-- A bid on another hash than that of the parent bid builds on the latest block hash. -/
  empty : (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash →
    (body.parentExecutionRequests gloas).isEmpty gloas = true ∧
      (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        state.latestBlockHash gloas
  /-- A bid on the hash of the parent bid carries the requests that the parent bid commits to. -/
  full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash →
    parentRequestsRoot config (state.latestExecutionPayloadBid gloas) gloas
        (body.parentExecutionRequests gloas) =
      .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot

/-- No builder deposit of a block can overflow the balance of a builder.

The bound reads all deposits of the block, whichever builder each one names. -/
structure BuilderDepositsFit (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (body : BeaconBlockBody preset fork) : Prop where
  /-- The deposits sum below `2^64`. -/
  sum : (((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.map
    (·.amount.toNat)).sum < 2 ^ 64
  /-- So does each balance with all of them. -/
  balances : ∀ builder ∈ (state.builders gloas).data, builder.balance.toNat +
    (((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.map
      (·.amount.toNat)).sum < 2 ^ 64

/-- The room that a parent payload and the withdrawals after it need in the builders' fields. -/
structure BuilderRoom (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (body : BeaconBlockBody preset fork) : Prop where
  /-- The balance of each builder covers what it owes, and each queued payment has an amount. -/
  payments : PaymentFacts state gloas
  /-- The builders stay within `2^40` after the deposits of one payload. -/
  builders : (state.builders gloas).data.size +
    preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40
  /-- The builder deposits of the block overflow no balance. -/
  balances : BuilderDepositsFit state gloas body
  /-- The epoch at which a builder that exits now can withdraw fits 64 bits. -/
  delay : (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64

/-- The withdrawal and consolidation requests succeed after the deposits of the parent payload.

This states what the proofs of those two requests give. -/
def ParentRequestsPass (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (body : BeaconBlockBody preset fork) : Prop :=
  ∀ settled deposited, settleParentPayment state gloas = .ok settled →
    (body.parentExecutionRequests gloas).appliedDeposits.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited →
    ∃ withdrawn, (body.parentExecutionRequests gloas).withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
          .ok withdrawn ∧
      ∃ consolidated, (body.parentExecutionRequests gloas).consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
          .ok consolidated

/-- The parent payload of a valid block succeeds, once its validator requests do. -/
theorem processParentExecutionPayload_exists_ok [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    {state : BeaconState preset fork}
    -- The state is from Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    -- An epoch has at least one slot.
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The block names a valid parent payload and carries the requests for it.
    (valid : ValidParent config state gloas body)
    -- The builders' fields have the room that the parent payload needs.
    (room : BuilderRoom config state gloas body)
    -- The withdrawal and consolidation requests of the parent payload succeed.
    (requests : ParentRequestsPass config state gloas body)
    -- The registry has at most `2^40` validators.
    (validators : state.validators.data.size ≤ 2 ^ 40)
    -- From Izar a late registration reads a balance and computes a sweep threshold in Gwei.
    (late : .pq ≤ fork → BalancesMatch state ∧
      65535 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64) :
    -- The parent payload processes.
    ∃ parented, processParentExecutionPayload config checks state gloas body =
        .ok parented ∧
      -- The latest block hash is then the parent block hash of the bid of the block.
      parented.latestBlockHash gloas =
        (body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  by_cases other : (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash
  · obtain ⟨empty, hash⟩ := valid.empty other
    exact ⟨state, processParentExecutionPayload_of_empty other empty, hash.symm⟩
  have full := Classical.not_not.mp other
  -- The payment of the parent, the deposits and the requests of validators keep the builders.
  obtain ⟨settled, settledOk⟩ := settleParentPayment_exists_ok (state := state)
    (gloas := gloas) slots
  obtain ⟨deposited, depositedOk⟩ := foldlM_processDepositRequest_exists_ok (preset := preset)
    gloas (Nat.le_trans (by decide) gloas)
    (body.parentExecutionRequests gloas).appliedDeposits.toList settled
  obtain ⟨withdrawn, withdrawnOk, consolidated, consolidatedOk⟩ :=
    requests settled deposited settledOk depositedOk
  have frame := builderFrame_validatorRequests depositedOk withdrawnOk consolidatedOk
  have builders : consolidated.builders = state.builders :=
    frame.builders.trans (settleParentPayment_builders settledOk)
  have slot : consolidated.slot = state.slot :=
    frame.slot.trans (payloadInputs_settleParentPayment settledOk).slot
  have delay : (getCurrentEpoch consolidated).toNat +
      config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
    simpa only [getCurrentEpoch, slot] using room.delay
  have few := room.builders
  have depositsFit := room.balances.sum
  -- The block applies its builder deposits, or none of them from Izar.
  obtain ⟨bound, applied⟩ : ((body.parentExecutionRequests gloas).appliedBuilderDeposits
        gloas).size ≤ preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ∧
      (((body.parentExecutionRequests gloas).appliedBuilderDeposits gloas).toList.map
        (·.amount.toNat)).sum ≤ (((body.parentExecutionRequests gloas).builderDeposits
          gloas).data.toList.map (·.amount.toNat)).sum := by
    unfold ExecutionRequests.appliedBuilderDeposits
    split
    · simp
    · exact ⟨((body.parentExecutionRequests gloas).builderDeposits gloas).bound, Nat.le_refl _⟩
  -- Each balance has room for every builder deposit of the block.
  obtain ⟨funded, fundedOk⟩ := foldlM_processBuilderDepositRequest_exists_ok (config := config)
    (checks := checks) (gloas := gloas) (state := consolidated)
    (high := 2 ^ 64 - 1 - (((body.parentExecutionRequests gloas).builderDeposits
      gloas).data.toList.map (·.amount.toNat)).sum)
    (requests := ((body.parentExecutionRequests gloas).appliedBuilderDeposits gloas).toList)
    (by rw [builders, Array.length_toList]; omega) delay
    (fun builder member => by
      rw [builders] at member
      have := room.balances.balances builder member
      omega)
    (by omega)
  -- Deposits of builders keep what each builder owes, which its balance covered before.
  have kept := foldlM_ok_invariant (fun s : BeaconState preset fork =>
      s.slot = consolidated.slot ∧
      s.builderPendingPayments = consolidated.builderPendingPayments ∧
      s.builderPendingWithdrawals = consolidated.builderPendingWithdrawals)
    (fun _ _ _ before ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact before) ⟨rfl, rfl, rfl⟩ fundedOk
  have rise := ListsRise.foldlM (w := 0) (b := 1)
    (fun _ _ _ ok => listsRise_processBuilderDepositRequest ok) fundedOk
  have owed : ∀ index, pendingBuilderTotal funded gloas index < 2 ^ 64 := by
    intro index
    have total : pendingBuilderTotal funded gloas index =
        pendingBuilderTotal settled gloas index := by
      simp only [pendingBuilderTotal, kept.2.1, kept.2.2, frame.payments, frame.withdrawals]
    have settledLe := (pendingBuilderTotal_settleParentPayment_le settledOk index).trans
      (Nat.add_le_add_left (lateParentValue_le index) _)
    have covered := room.payments.covered.covered index
    have balance : builderBalance state gloas index < 2 ^ 64 := by
      unfold builderBalance
      split
      · exact UInt64.toNat_lt _
      · decide
    omega
  have fundedFew : (funded.builders gloas).data.size ≤ 2 ^ 40 := by
    have := rise.builders gloas
    rw [builders, Array.length_toList] at this
    omega
  obtain ⟨exited, exitedOk⟩ := foldlM_processBuilderExitRequest_exists_ok (config := config)
    (gloas := gloas) (state := funded)
    (requests := ((body.parentExecutionRequests gloas).builderExits
      gloas).data.toList)
    (Nat.lt_of_le_of_lt fundedFew (by decide))
    (by simpa only [getCurrentEpoch, kept.1] using delay) owed
  -- The registrations run last at Heze, over the positions of the two registries.
  have exitedFrame := foldlM_ok_rel (fun s t : BeaconState preset fork =>
      SameSizes s t ∧ (t.builders gloas).data.size = (s.builders gloas).data.size)
    (fun _ => ⟨⟨rfl, rfl⟩, rfl⟩)
    (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩) (fun _ _ _ ok => by
      rcases processBuilderExitRequest_cases ok with rfl | ⟨_, _, _, _, _, stopped⟩
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
      · obtain ⟨_, _, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp stopped
        exact ⟨⟨rfl, rfl⟩, by simp [BeaconState.putBuilder]⟩) exitedOk
  have sizes : SameSizes state exited := by
    have settledSame : SameSizes state settled := by
      rw [settleParentPayment_eq settledOk]
      exact ⟨rfl, rfl⟩
    have fundedSame := foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
        exact ⟨rfl, rfl⟩) fundedOk
    have depositedSame := foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => by
        obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
        exact ⟨rfl, rfl⟩) depositedOk
    have withdrawnSame := foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => sameSizes_processWithdrawalRequest ok) withdrawnOk
    have consolidatedSame := foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => sameSizes_processConsolidationRequest ok) consolidatedOk
    exact settledSame.trans <| depositedSame.trans <| withdrawnSame.trans <|
      consolidatedSame.trans <| fundedSame.trans exitedFrame.1
  obtain ⟨registered, registeredOk⟩ := processParentPqRegistrations_exists_ok (state := exited)
    (body.parentExecutionRequests gloas) (by rw [sizes.1]; omega)
    (fun _ => by rw [exitedFrame.2]; omega)
    (fun pq => ⟨balancesMatch_of_sameSizes sizes (late pq).1, (late pq).2⟩)
  obtain ⟨bits, written⟩ := writeCircular_total (registered.executionPayloadAvailability
    gloas).bits state.latestBlockHeader.slot true
  refine ⟨{ registered with
    executionPayloadAvailability := fun _ => ⟨bits⟩
    latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash }, ?_,
    full.symm⟩
  have rooted := valid.full full
  unfold processParentExecutionPayload applyParentExecutionPayload processParentRequests
  simp only [full, ne_eq, not_true_eq_false, ↓reduceIte, rooted, ensure, settledOk,
    ← Array.foldlM_toList, depositedOk, withdrawnOk, consolidatedOk, fundedOk, exitedOk,
    registeredOk, written, liftAccessor, Except.mapError, bind,
    Except.bind, pure, Except.pure]

end Payload

/-! ## The next withdrawal index -/

/-- The exit of a validator keeps the next withdrawal index. -/
private theorem nextWithdrawalIndex_initiateValidatorExit {fork : Fork}
    {state after : BeaconState preset fork} {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    after.nextWithdrawalIndex = state.nextWithdrawalIndex := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  obtain ⟨_, rfl⟩ := setValidator_ok set
  unfold exitEpochAndUpdateChurnAtFork at queue
  split at queue
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    rfl

/-- A withdrawal request keeps the next withdrawal index. -/
private theorem nextWithdrawalIndex_processWithdrawalRequest {fork : Fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    after.nextWithdrawalIndex = state.nextWithdrawalIndex := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · rfl
  · exact nextWithdrawalIndex_initiateValidatorExit exited
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
    at withdrawn
  obtain ⟨_, _, _, _, withdrawn⟩ := withdrawn
  split at withdrawn
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at withdrawn
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := withdrawn
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    rfl
  · cases withdrawn
    rfl

/-- A consolidation request keeps the next withdrawal index. -/
private theorem nextWithdrawalIndex_processConsolidationRequest {fork : Fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    after.nextWithdrawalIndex = state.nextWithdrawalIndex := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · rfl
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, written⟩ := setValidator_ok run.switchedOk
    obtain ⟨_, excess⟩ := queueExcessActiveBalance_writes run.queuedOk
    rw [SwitchToCompoundingValidatorRun.result, excess]
    change run.switched.nextWithdrawalIndex = _
    rw [written]
    rfl
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    change run.written.nextWithdrawalIndex = _
    rw [written]
    rfl

/-- The parent payload keeps the next withdrawal index. -/
theorem nextWithdrawalIndex_processParentExecutionPayload {fork : Fork}
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    after.nextWithdrawalIndex = state.nextWithdrawalIndex := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, registeredOk, -, rfl⟩
  · rfl
  have rel {α : Type} {step : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ s x t, step s x = .ok t → t.nextWithdrawalIndex = s.nextWithdrawalIndex)
      {items : List α} {s t : BeaconState preset fork} (ok : items.foldlM step s = .ok t) :
      t.nextWithdrawalIndex = s.nextWithdrawalIndex :=
    foldlM_ok_rel (fun a b : BeaconState preset fork =>
      b.nextWithdrawalIndex = a.nextWithdrawalIndex) (fun _ => rfl)
      (fun one two => two.trans one) each ok
  have paid : settled.nextWithdrawalIndex = state.nextWithdrawalIndex := by
    rw [settleParentPayment_eq settledOk]
  have registered := processParentPqRegistrations_of (fun a b : BeaconState preset fork =>
      b.nextWithdrawalIndex = a.nextWithdrawalIndex) (fun _ => rfl)
    (fun one two => two.trans one) (fun _ _ _ => rfl) (fun run => by
      obtain ⟨_, _, _, rfl, -⟩ := run.after_eq
      rfl) registeredOk
  exact registered.trans <| (rel (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok; rfl) exitsOk).trans <|
    (rel (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; rfl) buildersOk).trans <|
    (rel (fun _ _ _ ok => nextWithdrawalIndex_processConsolidationRequest ok)
      consolidationsOk).trans <|
    (rel (fun _ _ _ ok => nextWithdrawalIndex_processWithdrawalRequest ok) withdrawalsOk).trans <|
    (rel (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processDepositRequest_fields ok; rfl) depositsOk).trans paid

/-! ## The withdrawals -/

/-- After the parent payload each queued builder withdrawal still has a positive amount. -/
theorem queuedWithdrawalsFunded_processParentExecutionPayload {fork : Fork}
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} (queued : QueuedWithdrawalsFunded state gloas)
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    QueuedWithdrawalsFunded after gloas := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, registeredOk, -, rfl⟩
  · exact queued
  have validators := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have builders := builderRequests_paymentFields buildersOk exitsOk
  intro entry member
  change entry ∈ (BeaconState.builderPendingWithdrawals _ gloas).data.toList at member
  rw [(builderFrame_parentPqRegistrations registeredOk).withdrawals, builders.2.2.1,
    validators.withdrawals] at member
  exact (settleParentPayment_queue settledOk entry member).elim (queued entry) id

/-- The withdrawals of a block succeed after its parent payload and its header.

The parent payload may carry any requests. -/
theorem processWithdrawals_exists_ok_of_parent {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {state parented headed : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The preset meets the bounds of the withdrawals.
    (fits : preset.WithdrawalsFit)
    -- The state meets the invariant.
    (holds : Invariant state)
    -- The registry has at least one validator.
    (nonempty : 0 < state.validators.data.size)
    -- The registry has at most `2^40` validators.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The builders stay within `2^40` after the deposits of one payload.
    (buildersFit : (state.builders gloas).data.size +
      preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    -- The balance of each builder covers what it owes and what the late path may add.
    (debt : BuilderDebtCovered state gloas)
    -- Each queued builder withdrawal has a positive amount.
    (queued : QueuedWithdrawalsFunded state gloas)
    -- The indices of one payload of withdrawals fit 64 bits.
    (indexRoom : (state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)).toNat +
      preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The queue of partial withdrawals is within its limit.
    (partialsFit : (state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size ≤
      preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat)
    -- The parent payload of the block processes.
    (parentOk : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header of the block then processes.
    (headedOk : processBlockHeader parented block = .ok headed)
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    (payload : Until .glamsterdam fork (ExecutionPayload preset fork)) :
    -- The withdrawals then process.
    ∃ withdrawn, processWithdrawals headed capella payload = .ok withdrawn := by
  obtain ⟨settled, -, -⟩ := debt.headed parentOk headedOk
  have parentHolds := (frame_processParentExecutionPayload parentOk).toFrame.invariant holds
  have size : parented.validators.data.size = state.validators.data.size :=
    processParentExecutionPayload_step_of
      (fun s t => t.validators.data.size = s.validators.data.size) (fun _ => rfl)
      (fun one two => two.trans one) (fun _ same => by rw [same])
      (fun ok => (sameSizes_processWithdrawalRequest ok).1)
      (fun ok => (sameSizes_processConsolidationRequest ok).1) parentOk
  have rise := listsRise_processParentExecutionPayload parentOk
  have index := nextWithdrawalIndex_processParentExecutionPayload parentOk
  have funded := queuedWithdrawalsFunded_processParentExecutionPayload queued parentOk
  -- The header changes only the latest block header.
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
  refine WithdrawalsPass.processWithdrawals_ok fits (gloas := gloas) ?_ capella payload
  exact
    { nonempty := by rw [size]; exact nonempty
      validatorsFit := by rw [size]; exact validatorsFit
      buildersFit := (rise.builders gloas).trans buildersFit
      balancesMatch := parentHolds.balancesMatch
      sweepStartInside := parentHolds.sweepStartInside
      builderSweepStartInside := parentHolds.builderSweepStartInside
      partialWithdrawalsInside := parentHolds.partialWithdrawalsInside
      -- A withdrawal of a positive amount names a builder with a positive balance.
      queuedInside := fun pending member =>
        withdrawal_builderIndex_lt_of_covered settled.covered member (funded pending member)
      queuedCovered := fun index =>
        Nat.le_trans (Nat.le_add_right _ _) (settled.covered index)
      indexRoom := by rw [index]; exact indexRoom
      partialsFit := Nat.lt_of_le_of_lt (rise.partials _ partialsFit) (UInt64.toNat_lt _) }

end EthLib.Consensus
