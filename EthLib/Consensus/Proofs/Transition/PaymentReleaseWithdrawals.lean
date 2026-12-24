module

public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.PaymentRelease
public import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
public import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: the withdrawals of a block and the bids it pays

From Gloas the builder of a block pays its proposer through a pending payment.

Inside a block, the withdrawals take a prefix of the queue of builder withdrawals.

So the steps of a block are named by a relation where the queue may lose a prefix.

At a block whose parent is full, that prefix is as long as the payload allows.

[EIP-7732] adds the builders, their bids, their payments and their withdrawals.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A step that queues the withdrawals of open payments, then may drop a prefix of the queue.

Unlike a release step, it does not keep the withdrawal of a payment open before and after it.

The chain of steps never reads that.

It would also stop such steps from following each other. -/
structure PaymentStep (state after : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (released : List Slot) : Prop where
  -- No slot is twice in the list.
  nodup : released.Nodup
  -- The withdrawals of the list follow the queue before the step, in the order of the list.
  --
  -- The step then drops a prefix of that queue.
  --
  -- So the queue loses that prefix after it gains the released withdrawals.
  queue : ∃ count, (after.builderPendingWithdrawals gloas).data.toList =
    ((state.builderPendingWithdrawals gloas).data.toList ++
      released.map (openWithdrawal state gloas)).drop count
  opened : ∀ slot ∈ released, PaymentOpen state gloas slot
  -- Each slot of the list is before the slot of the state.
  past : ∀ slot ∈ released, slot < state.slot
  -- Each payment of the list is closed after the step.
  closes : ∀ slot ∈ released, ¬ PaymentOpen after gloas slot
  -- A payment open after the step was open before it, or is at the slot of the state or later.
  noReopen : ∀ slot, PaymentOpen after gloas slot →
    PaymentOpen state gloas slot ∨ state.slot ≤ slot
  -- The slot of the state does not go back.
  forward : state.slot ≤ after.slot

/-- A step keeps each queued builder withdrawal funded.

It queues only the withdrawals of open payments, and it drops a prefix of the queue. -/
theorem PaymentStep.queuedFunded {gloas : .glamsterdam ≤ fork} {released : List Slot}
    (step : PaymentStep state after gloas released)
    (funded : QueuedWithdrawalsFunded state gloas) : QueuedWithdrawalsFunded after gloas := by
  intro pending member
  obtain ⟨count, queue⟩ := step.queue
  rw [queue] at member
  rcases List.mem_append.mp (List.mem_of_mem_drop member) with old | new
  · exact funded pending old
  · obtain ⟨slot, paid, rfl⟩ := List.mem_map.mp new
    exact openWithdrawal_amount_pos (step.opened slot paid)

/-- A step that releases payments and closes each of them is such a step, with nothing dropped. -/
theorem PaymentStep.of_release {gloas : .glamsterdam ≤ fork} {released : List Slot}
    (release : PaymentRelease state after gloas released)
    (closes : ∀ slot ∈ released, ¬ PaymentOpen after gloas slot) :
    PaymentStep state after gloas released := by
  refine ⟨release.nodup, ⟨0, ?_⟩, release.opened, release.past, closes, release.noReopen,
    release.forward⟩
  simp [release.queue]

/-- A release, then a step that releases nothing, form one step.

The released payments must be closed after the second step.

That step may drop a prefix of the queue. -/
theorem PaymentStep.of_release_trans {gloas : .glamsterdam ≤ fork}
    {middle : BeaconState preset fork} {released : List Slot}
    (release : PaymentRelease state middle gloas released)
    (step : PaymentStep middle after gloas [])
    (closes : ∀ slot ∈ released, ¬ PaymentOpen after gloas slot) :
    PaymentStep state after gloas released := by
  obtain ⟨count, queue⟩ := step.queue
  refine ⟨release.nodup, ⟨count, ?_⟩, release.opened, release.past, closes, ?_,
    UInt64.le_trans release.forward step.forward⟩
  · rw [queue, release.queue]
    simp
  · intro slot open_after
    rcases step.noReopen slot open_after with open_middle | later
    · exact release.noReopen slot open_middle
    · exact Or.inr (UInt64.le_trans release.forward later)

/-- A payment closed before a step and older than its slot stays closed after the step. -/
theorem PaymentStep.keepsClosed {gloas : .glamsterdam ≤ fork} {released : List Slot}
    {slot : Slot} (step : PaymentStep state after gloas released)
    (closed : ¬ PaymentOpen state gloas slot) (past : slot < state.slot) :
    ¬ PaymentOpen after gloas slot := by
  intro open_after
  rcases step.noReopen slot open_after with open_before | later
  · exact closed open_before
  · exact absurd later (UInt64.not_le.mpr past)

/-- A step that releases payments, then a step that releases none, release those payments together.

The second step may drop more of the queue, and it keeps each released payment closed. -/
theorem PaymentStep.trans_nil {gloas : .glamsterdam ≤ fork}
    {first second third : BeaconState preset fork} {released : List Slot}
    (one : PaymentStep first second gloas released) (two : PaymentStep second third gloas []) :
    PaymentStep first third gloas released := by
  obtain ⟨one_count, one_queue⟩ := one.queue
  obtain ⟨two_count, two_queue⟩ := two.queue
  refine ⟨one.nodup, ⟨one_count + two_count, ?_⟩, one.opened, one.past, ?_, ?_,
    UInt64.le_trans one.forward two.forward⟩
  · rw [two_queue, one_queue]
    simp [List.drop_drop]
  · exact fun slot mem => two.keepsClosed (one.closes slot mem)
      (UInt64.lt_of_lt_of_le (one.past slot mem) one.forward)
  · intro slot open_third
    rcases two.noReopen slot open_third with open_second | later
    · rcases one.noReopen slot open_second with open_first | later
      · exact Or.inl open_first
      · exact Or.inr later
    · exact Or.inr (UInt64.le_trans one.forward later)

/-- The withdrawals of a block release no payment, and drop a prefix of the queue. -/
theorem processWithdrawals_paymentStep {gloas : .glamsterdam ≤ fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    PaymentStep state after gloas [] := by
  have inputs := payloadInputs_processWithdrawals computed
  have payments := processWithdrawals_payments gloas computed
  refine processWithdrawals_of (fun s t => PaymentStep s t gloas [])
    (.of_release (.refl state gloas) nofun) (fun {expected} _ applied => ?_) computed
  · have queue := (applyExpectedWithdrawals_builderQueues gloas applied).2
    have positions := slotPaymentPosition_congr inputs.slot
    have header : after.latestBlockHeader.slot = state.latestBlockHeader.slot := by
      rw [inputs.latestBlockHeader]
    have bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas :=
      congrFun inputs.latestExecutionPayloadBid gloas
    have read : ∀ position,
        (paymentAt after gloas position).withdrawal = (paymentAt state gloas position).withdrawal :=
      fun position => by simp only [paymentAt, payments]
    refine ⟨List.nodup_nil, ⟨expected.processedBuilderWithdrawalsCount.toNat, ?_⟩, nofun, nofun,
      nofun, fun slot opened => Or.inl ((paymentOpen_congr positions header bid read slot).mp
        opened), by rw [inputs.slot]; exact UInt64.le_refl _⟩
    simpa using queue

/-! ## The queue of builder withdrawals at a block with a full parent -/

/-- The withdrawal that pays a queued builder withdrawal read at position `i` from index `start`.
-/
def builderQueueWithdrawal (start : WithdrawalIndex) (i : Nat)
    (pending : BuilderPendingWithdrawal) : Withdrawal where
  index := start + UInt64.ofNat i
  validatorIndex := convertBuilderIndexToValidatorIndex pending.builderIndex
  address := pending.feeRecipient
  amount := pending.amount

/-- The loop of the queued builder withdrawals reads as many entries as fit, and pays them in order.
-/
private theorem getBuilderWithdrawals_loop_exact {limit : UInt64} :
    -- The rest `queue`, the `withdrawals` so far, the `next` index and the count `processed`.
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat) {result : WithdrawalsPart},
    -- The withdrawals so far are within the limit.
    withdrawals.size ≤ limit.toNat →
    -- The loop with no prior withdrawals gives `result`.
    getBuilderWithdrawals.loop #[] limit queue withdrawals next processed = .ok result →
    -- It reads the entries that fit under the limit.
    result.processedCount = processed + min queue.length (limit.toNat - withdrawals.size) ∧
      -- It pays them in order, from the index `next`.
      result.withdrawals.toList = withdrawals.toList ++
        (queue.take (min queue.length (limit.toNat - withdrawals.size))).mapIdx
          (builderQueueWithdrawal next)
  | [], _, _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | pending :: rest, withdrawals, next, processed, _, within, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · rename_i full
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      have : limit.toNat - withdrawals.size = 0 := by simp at full; omega
      simp [this]
    · rename_i room
      simp only [List.size_toArray, List.length_nil, Nat.zero_add, Nat.not_le] at room
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨stepNext, stepped, rfl, rfl⟩ := appendedOk
      simp only [liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff] at stepped
      obtain ⟨fits, succ⟩ := stepped
      simp only [UInt64.toNat_one] at fits succ
      have following_eq : stepNext = next + 1 := UInt64.toNat_inj.mp (by
        rw [succ, UInt64.toNat_add, UInt64.toNat_one]; omega)
      subst following_eq
      obtain ⟨count, paid⟩ := getBuilderWithdrawals_loop_exact rest _ _ _
        (by simp; omega) loopOk
      have fit : min (rest.length + 1) (limit.toNat - withdrawals.size) =
          min rest.length (limit.toNat - (withdrawals.size + 1)) + 1 := by omega
      simp only [Array.size_push] at count paid
      refine ⟨by simp only [List.length_cons, fit]; omega, ?_⟩
      rw [paid]
      simp only [List.length_cons, fit, List.take_succ_cons, List.mapIdx_cons, Array.toList_push,
        List.append_assoc, List.singleton_append]
      congr 2
      · simp [builderQueueWithdrawal]
      · congr 1
        funext i p
        simp only [builderQueueWithdrawal, Withdrawal.mk.injEq, and_true]
        rw [UInt64.add_assoc]
        congr 1
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add, UInt64.toNat_ofNat]
        omega

/-- The number of queued builder withdrawals that a payload pays from a queue.

It pays as many as fit, up to one less than the most withdrawals of a payload. -/
def builderQueuePaid (preset : Preset) (queue : List BuilderPendingWithdrawal) : Nat :=
  min queue.length (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1)

/-- At a block whose parent is full, the withdrawals pay the front of the builder queue and drop it.

They pay `builderQueuePaid` entries, the first withdrawals of the payload, in queue order. -/
theorem processWithdrawals_builderQueue_of_full
    -- The fork is Gloas, so also Capella, or later.
    {gloas : .glamsterdam ≤ fork} {capella : .shapella ≤ fork}
    -- The payload of the block, which from Gloas the step does not read.
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- The parent block of the state is full.
    (full : isParentBlockFull state gloas = true)
    -- The withdrawals take `state` to `after`.
    (computed : processWithdrawals state capella payload = .ok after) :
    -- The queue loses its first `builderQueuePaid` entries.
    (after.builderPendingWithdrawals gloas).data.toList =
        (state.builderPendingWithdrawals gloas).data.toList.drop
          (builderQueuePaid preset (state.builderPendingWithdrawals gloas).data.toList) ∧
      -- The payload pays those entries first, from the next withdrawal index, one index each.
      (after.payloadExpectedWithdrawals gloas).data.toList.take
          (builderQueuePaid preset (state.builderPendingWithdrawals gloas).data.toList) =
        ((state.builderPendingWithdrawals gloas).data.toList.take
          (builderQueuePaid preset (state.builderPendingWithdrawals gloas).data.toList)).mapIdx
            (builderQueueWithdrawal (state.nextWithdrawalIndex capella)) := by
  obtain ⟨expected, expectedOk, appliedOk, recorded⟩ :=
    processWithdrawals_recorded gloas full computed
  obtain ⟨builders, partials, buildersSweep, sweep, _, _, _, _, count, _, _, _, whole, counted,
    buildersOk, -⟩ := getExpectedWithdrawals_parts expectedOk
  have read := buildersOk gloas
  unfold getBuilderWithdrawals at read
  simp only [bind_ok_iff, ensure_ok_iff] at read
  obtain ⟨limit, limitOk, _, -, loopOk⟩ := read
  have room := room_of_subChecked limitOk
  obtain ⟨processed, paid⟩ := getBuilderWithdrawals_loop_exact _ #[] _ 0 (by simp) loopOk
  simp only [List.size_toArray, List.length_nil, Nat.sub_zero, Nat.zero_add, List.nil_append]
    at processed paid
  have limitEq : limit.toNat = preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 := by omega
  rw [limitEq] at processed paid
  refine ⟨?_, ?_⟩
  · rw [(applyExpectedWithdrawals_builderQueues gloas appliedOk).2, counted, processed]
    rfl
  · rw [recorded, whole]
    simp only [Array.toList_append, List.append_assoc]
    rw [paid, List.take_left' (by simp [builderQueuePaid])]
    rfl

end EthLib.Consensus
