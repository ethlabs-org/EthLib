module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.ParentPayload

/-!
# Proofs: the parent payload

These proofs state what the step on the payload of the parent checks and changes.

They cover an empty parent and a full parent.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-- An empty parent leaves the state as it is when the block carries no request. -/
theorem processParentExecutionPayload_of_empty {body : BeaconBlockBody preset fork}
    (empty : (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash)
    (noRequest : (body.parentExecutionRequests gloas).isEmpty gloas = true) :
    processParentExecutionPayload config checks state gloas body = .ok state := by
  simp [processParentExecutionPayload, empty, noRequest, ensure, bind, Except.bind, pure,
    Except.pure]

/-- An empty parent rejects a block that carries a request. -/
theorem processParentExecutionPayload_of_empty_requests {body : BeaconBlockBody preset fork}
    (empty : (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash)
    (requests : (body.parentExecutionRequests gloas).isEmpty gloas = false) :
    processParentExecutionPayload config checks state gloas body =
      .error (.parentRequestsNotEmpty ((body.parentExecutionRequests gloas).count gloas)) := by
  simp [processParentExecutionPayload, empty, requests, ensure, bind, Except.bind]

/-- A parent payload step succeeds only when four lists of requests fit their limits.

An empty parent takes no request, and the types of the lists bound the counts of a full parent. -/
theorem processParentExecutionPayload_counts {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    (body.parentExecutionRequests gloas).withdrawals.data.size ≤
        preset.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD.toNat ∧
      (body.parentExecutionRequests gloas).consolidations.data.size ≤
        preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat ∧
      ((body.parentExecutionRequests gloas).builderDeposits gloas).data.size ≤
        preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ∧
      ((body.parentExecutionRequests gloas).builderExits gloas).data.size ≤
        preset.MAX_BUILDER_EXIT_REQUESTS_PER_PAYLOAD.toNat ∧
      ∀ heze : .hegota ≤ fork,
        ((body.parentExecutionRequests gloas).validatorPqRegistrations heze).data.size ≤
          preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat ∧
        ((body.parentExecutionRequests gloas).builderPqRegistrations heze).data.size ≤
          preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat := by
  unfold processParentExecutionPayload at computed
  dsimp only at computed
  -- A bid that does not build on the parent bid finds the parent empty.
  split at computed
  · obtain ⟨_, empty, -⟩ := bind_ok_iff.mp computed
    rw [ensure_ok_iff] at empty
    simp only [ExecutionRequests.isEmpty, ExecutionRequests.pqCount, Bool.and_eq_true,
      Array.isEmpty_iff, beq_iff_eq] at empty
    obtain ⟨⟨⟨⟨⟨-, withdrawals⟩, consolidations⟩, builderDeposits⟩, exits⟩, registrations⟩ := empty
    refine ⟨by simp [withdrawals], by simp [consolidations], by simp [builderDeposits],
      by simp [exits], fun heze => ?_⟩
    simp only [heze, ↓reduceDIte] at registrations
    split at registrations <;> omega
  -- For a full parent, the type of each list of requests bounds its count.
  · exact ⟨(body.parentExecutionRequests gloas).withdrawals.bound,
      (body.parentExecutionRequests gloas).consolidations.bound,
      ((body.parentExecutionRequests gloas).builderDeposits gloas).bound,
      ((body.parentExecutionRequests gloas).builderExits gloas).bound,
      fun heze => ⟨((body.parentExecutionRequests gloas).validatorPqRegistrations heze).bound,
        ((body.parentExecutionRequests gloas).builderPqRegistrations heze).bound⟩⟩

/-- At PQ a pre-fork parent commits to Heze requests. Both PQ-only lists must be empty. -/
theorem parentRequestsRoot_of_pq {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork} (pq : .pq ≤ fork) :
    parentRequestsRoot config parentBid gloas requests =
      (if computeEpochAtSlot preset parentBid.slot < config.PQ_FORK_EPOCH then do
        checkCount (requests.voluntaryExits pq).data.size 0
        checkCount (requests.validatorPreregistrations pq).data.size 0
        liftSsz (Serialization.Ssz.SszType.hashTreeRoot
          (requests.toHeze (Nat.le_trans (by decide) pq)))
      else liftSsz (Serialization.Ssz.SszType.hashTreeRoot requests)) := by
  simp only [parentRequestsRoot, pq, ↓reduceDIte]

/-- At Heze, the requests for a full parent from before Heze take the Gloas root.

They must hold no PQ registration, or the step fails with their number. -/
theorem parentRequestsRoot_of_before {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork} (heze : .hegota ≤ fork) (early : fork < .pq)
    (before : computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH) :
    parentRequestsRoot config parentBid gloas requests =
      if requests.pqCount = 0 then
        liftSsz (Serialization.Ssz.SszType.hashTreeRoot (requests.toGloas gloas))
      else .error (.preForkParentPqRegistrations requests.pqCount) := by
  by_cases none : requests.pqCount = 0 <;>
    simp [parentRequestsRoot, heze, before, none, ensure, bind, Except.bind,
      show ¬ Fork.pq ≤ fork from Nat.not_le_of_lt early]

/-- Before PQ, the requests take their own root unless Heze needs the Gloas root. -/
theorem parentRequestsRoot_of_not_before {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork} (early : fork < .pq)
    (late : ¬(.hegota ≤ fork ∧ computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH)) :
    parentRequestsRoot config parentBid gloas requests =
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot requests) := by
  simp only [parentRequestsRoot, late, show ¬ Fork.pq ≤ fork from Nat.not_le_of_lt early,
    ↓reduceIte, ↓reduceDIte]

/-- From Gloas through Heze, a full parent settles the builder payment, then runs its requests.

The checks of the counts of the requests come before, and are left out here. -/
theorem applyParentExecutionPayload_ok {requests : ExecutionRequests preset fork}
    (early : fork < .pq)
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    ∃ settled deposited withdrawn consolidated builderDeposited exited validatorRegistrations
      builderRegistrations bits,
      settleParentPayment state gloas = .ok settled ∧
      -- The deposits run first, then the withdrawals and the consolidations.
      requests.deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
      requests.withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
        .ok withdrawn ∧
      requests.consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
        .ok consolidated ∧
      -- The requests of builders run last.
      (requests.builderDeposits gloas).data.toList.foldlM
        (processBuilderDepositRequest config checks · gloas ·) consolidated =
        .ok builderDeposited ∧
      (requests.builderExits gloas).data.toList.foldlM
        (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
      -- From Heze the PQ registrations of validators, then those of builders, run.
      processParentPqRegistrations exited requests = .ok { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } ∧
      -- It then marks the slot of the parent as having a payload.
      writeCircular (exited.executionPayloadAvailability gloas).bits
        state.latestBlockHeader.slot true = .ok bits ∧
      -- The hash of the parent bid becomes the latest block hash.
      after = { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations
        executionPayloadAvailability := fun _ => ⟨bits⟩
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } := by
  simp only [bind_ok_iff, applyParentExecutionPayload, processParentRequests, pure, Except.pure,
    Except.ok.injEq, ← Array.foldlM_toList, show ¬ Fork.pq ≤ fork from Nat.not_le_of_lt early,
    ↓reduceDIte] at computed
  obtain ⟨settled, settledOk, _, ⟨deposited, depositsOk,
    withdrawn, withdrawalsOk, consolidated, consolidationsOk, builderDeposited, buildersOk,
    exited, exitsOk, registered⟩, bits, written, rfl⟩ := computed
  obtain ⟨validatorRegistrations, builderRegistrations, rfl⟩ :=
    processParentPqRegistrations_eq registered
  exact ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited,
    validatorRegistrations, builderRegistrations, bits, settledOk, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, registered, liftAccessor_ok.mp written, rfl⟩

/-- From PQ, a full parent settles its builder's payment and runs its requests in order.

After the builder exits come the preregistrations, then the voluntary exits. -/
theorem applyParentExecutionPayload_ok_of_pq {requests : ExecutionRequests preset fork}
    (pq : .pq ≤ fork)
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    ∃ settled deposited withdrawn consolidated builderDeposited exited registered preregistered
      requested bits,
      settleParentPayment state gloas = .ok settled ∧
      requests.deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
      requests.withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
        .ok withdrawn ∧
      requests.consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
        .ok consolidated ∧
      (requests.builderDeposits gloas).data.toList.foldlM
        (processBuilderDepositRequest config checks · gloas ·) consolidated =
        .ok builderDeposited ∧
      (requests.builderExits gloas).data.toList.foldlM
        (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
      (requests.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.toList.foldlM
        (processValidatorPqRegistrationRequestPq · pq ·) exited = .ok registered ∧
      (requests.validatorPreregistrations pq).data.toList.foldlM
        (processValidatorPreregistrationRequest · pq ·) registered = .ok preregistered ∧
      (requests.voluntaryExits pq).data.toList.foldlM
        (processVoluntaryExitRequest config · pq ·) preregistered = .ok requested ∧
      writeCircular (requested.executionPayloadAvailability gloas).bits
        state.latestBlockHeader.slot true = .ok bits ∧
      after = { requested with
        executionPayloadAvailability := fun _ => ⟨bits⟩
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } := by
  simp only [bind_ok_iff, applyParentExecutionPayload, processParentRequests, pure, Except.pure,
    Except.ok.injEq, ← Array.foldlM_toList, pq, ↓reduceDIte] at computed
  obtain ⟨settled, settledOk, _, ⟨deposited, depositsOk,
    withdrawn, withdrawalsOk, consolidated, consolidationsOk, builderDeposited, buildersOk,
    exited, exitsOk, registered, registeredOk, preregistered, preregisteredOk, requestedOk⟩,
    bits, written, rfl⟩ := computed
  exact ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, registered,
    preregistered, _, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
    exitsOk, registeredOk, preregisteredOk, requestedOk, liftAccessor_ok.mp written, rfl⟩

/-- A parent payload step that succeeds finds the parent empty or full.

An empty parent takes no request and leaves the state as it is.

A full parent settles the payment of its builder, then runs each list of its requests in order.

The check of the root of the requests comes before, and is left out here. -/
theorem processParentExecutionPayload_ok {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    ((body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
        (state.latestExecutionPayloadBid gloas).blockHash ∧
      (body.parentExecutionRequests gloas).isEmpty gloas = true ∧ after = state) ∨
    ((body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash ∧ fork < .pq ∧
      ∃ settled deposited withdrawn consolidated builderDeposited exited validatorRegistrations
        builderRegistrations bits,
        settleParentPayment state gloas = .ok settled ∧
        -- The deposits run first, then the withdrawals and the consolidations.
        (body.parentExecutionRequests gloas).deposits.data.toList.foldlM
          (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
        (body.parentExecutionRequests gloas).withdrawals.data.toList.foldlM
          (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
          .ok withdrawn ∧
        (body.parentExecutionRequests gloas).consolidations.data.toList.foldlM
          (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
          .ok consolidated ∧
        -- The requests of builders run last.
        ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.foldlM
          (processBuilderDepositRequest config checks · gloas ·) consolidated =
          .ok builderDeposited ∧
        ((body.parentExecutionRequests gloas).builderExits gloas).data.toList.foldlM
          (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
        -- From Heze the PQ registrations of validators, then those of builders, run.
        processParentPqRegistrations exited (body.parentExecutionRequests gloas) = .ok { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations } ∧
        -- It then marks the slot of the parent as having a payload.
        writeCircular (exited.executionPayloadAvailability gloas).bits
          state.latestBlockHeader.slot true = .ok bits ∧
        -- The hash of the parent bid becomes the latest block hash.
        after = { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations
          executionPayloadAvailability := fun _ => ⟨bits⟩
          latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash }) ∨
    -- From PQ a full parent runs the preregistrations and the voluntary exits instead.
    ((body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash ∧ .pq ≤ fork ∧
      applyParentExecutionPayload config checks state gloas (body.parentExecutionRequests gloas) =
        .ok after) := by
  unfold processParentExecutionPayload at computed
  dsimp only at computed
  split at computed
  · rename_i empty
    obtain ⟨_, noRequest, done⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq] at done
    exact .inl ⟨empty, ensure_ok_iff.mp noRequest, done.symm⟩
  rename_i full
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, -, -, -, applied⟩ := computed
  by_cases pq : .pq ≤ fork
  · exact .inr (.inr ⟨Decidable.of_not_not full, pq, applied⟩)
  · exact .inr (.inl ⟨Decidable.of_not_not full, Nat.lt_of_not_le pq,
      applyParentExecutionPayload_ok (Nat.lt_of_not_le pq) applied⟩)

/-- At every fork from Gloas, the final writes use the state returned by the parent requests. -/
theorem applyParentExecutionPayload_writes {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    ∃ settled requested bits,
      settleParentPayment state gloas = .ok settled ∧
      processParentRequests config checks settled gloas requests = .ok requested ∧
      writeCircular (requested.executionPayloadAvailability gloas).bits
        state.latestBlockHeader.slot true = .ok bits ∧
      after = { requested with
        executionPayloadAvailability := fun _ => ⟨bits⟩
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } := by
  simp only [applyParentExecutionPayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at computed
  obtain ⟨settled, paid, requested, ran, bits, written, rfl⟩ :=
    computed
  exact ⟨settled, requested, bits, paid, ran, liftAccessor_ok.mp written, rfl⟩

/-- From Gloas on, an empty parent keeps the state and a full parent applies its requests. -/
theorem processParentExecutionPayload_cases {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    after = state ∨ applyParentExecutionPayload config checks state gloas
      (body.parentExecutionRequests gloas) = .ok after := by
  unfold processParentExecutionPayload at computed
  dsimp only at computed
  split at computed
  · obtain ⟨_, _, eq⟩ := bind_ok_iff.mp computed
    cases eq
    exact .inl rfl
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, _, _, applied⟩ := computed
    exact .inr applied

/-- A full parent makes the hash of its bid the latest block hash. -/
theorem applyParentExecutionPayload_latestBlockHash {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    after.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).blockHash := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := applyParentExecutionPayload_writes computed
  rfl

/-- A full parent marks its slot as having a payload.

The bit of its slot, modulo the length of the record, is set. -/
theorem applyParentExecutionPayload_available {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    (after.executionPayloadAvailability gloas).bits[
      (state.latestBlockHeader.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some true := by
  obtain ⟨_, _, _, _, _, written, rfl⟩ := applyParentExecutionPayload_writes computed
  exact getElem?_writeCircular written

/-- The payment of the parent's builder changes only the queues of builder payments and withdrawals.
-/
theorem settleParentPayment_eq (computed : settleParentPayment state gloas = .ok after) :
    after = { state with
      builderPendingWithdrawals := after.builderPendingWithdrawals
      builderPendingPayments := after.builderPendingPayments } := by
  unfold settleParentPayment at computed
  split at computed
  · have set := liftAccessor_ok.mp computed
    unfold settleBuilderPayment at set
    split at set
    · cases set
      rfl
    · cases set
  · dsimp only at computed
    split at computed <;> cases computed <;> rfl

/-- The payment of the parent's builder changes no pending payment but the one it settles.

That one is at the position of the parent's slot, when the parent is of this epoch or the last. -/
theorem settleParentPayment_payments
    (computed : settleParentPayment state gloas = .ok after) (index : Nat)
    (inRange : index < 2 * preset.SLOTS_PER_EPOCH.toNat)
    (other : (parentPaymentPosition state).map UInt64.toNat ≠ some index) :
    (after.builderPendingPayments gloas)[index] = (state.builderPendingPayments gloas)[index] := by
  unfold settleParentPayment at computed
  split at computed
  · rename_i position settled
    obtain ⟨_, payments, _⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp computed)
    rw [settled] at other
    simp only [Option.map_some, ne_eq, Option.some.injEq] at other
    simp only [payments]
    exact Serialization.Ssz.RootedVector.getElem_set_ne _ _ _ _ other
  · dsimp only at computed
    split at computed <;> cases computed <;> rfl

/-- The payment of the parent's builder keeps the registry of builders. -/
theorem settleParentPayment_builders (computed : settleParentPayment state gloas = .ok after) :
    after.builders = state.builders := by
  rw [settleParentPayment_eq computed]

/-- From PQ, a late registration keeps the state, or writes one validator's eligibility epoch.

It then appends a registration of that validator of the registry.

That validator passed every check of `lateRegistrationAccepted`, so it had no registration.

Its eligibility epoch becomes the next epoch. -/
theorem processValidatorPqRegistrationRequestPq_eq {pq : .pq ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequestPq state pq request = .ok after) :
    after = state ∨ ∃ (position : Nat) (inside : position < state.validators.data.size)
      (index : ValidatorIndex) (eligibility : Epoch),
      index.toNat = position ∧
      lateRegistrationAccepted state pq state.validators.data[position] index request = true ∧
      eligibility.toNat = (getCurrentEpoch state).toNat + 1 ∧
      after = writeLateRegistration state pq position inside index eligibility request.pqData := by
  unfold processValidatorPqRegistrationRequestPq at computed
  cases found : findValidatorByPubkey state request.validatorPubkey with
  | none =>
    simp only [found, pure, Except.pure, Except.ok.injEq] at computed
    exact .inl computed.symm
  | some position =>
    simp only [found, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at computed
    obtain ⟨index, indexOk, computed⟩ := computed
    have indexNat := (Uint64.ofNatChecked_ok_iff.mp indexOk).2
    by_cases accepted :
        lateRegistrationAccepted state pq state.validators.data[position] index request = true
    · simp only [accepted, ↓reduceIte, bind_ok_iff, liftAccessor_ok, mapError_ok_iff, pure,
        Except.pure, Except.ok.injEq] at computed
      obtain ⟨eligibility, added, rfl⟩ := computed
      exact .inr ⟨position.val, position.isLt, index, eligibility, indexNat, accepted,
        (Uint64.addChecked_ok_iff.mp added).2, rfl⟩
    · have refused : lateRegistrationAccepted state pq state.validators.data[position] index
          request = false := by simpa using accepted
      simp only [refused, ↓reduceIte, Bool.false_eq_true, pure, Except.pure,
        Except.ok.injEq] at computed
      exact .inl computed.symm

end EthLib.Consensus
