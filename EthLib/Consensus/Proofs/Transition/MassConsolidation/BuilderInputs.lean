module

public import EthLib.Consensus.Proofs.Transition.BuilderRequests

/-!
# The builder deposits of a payload credit exactly the accepted amounts

A parent payload runs its builder deposit requests in turn, each on the state the previous one left.

This module classifies each request on its own intermediate state, as `builderDepositAccepted`.

It reads the builder prefix, the preregistration, the known key and, before PQ, the signature.

A successful fold leaves the validator balances and the pending deposits unchanged.

It raises `builderBalanceSum` by exactly the sum of the accepted amounts.

Heze runs them with `for_ops` (heze/beacon-chain.md:528 at consensus-specs d6491af02).

Heze keeps Gloas's `process_builder_deposit_request` (gloas/beacon-chain.md:2360–2386).

PQ modifies it (pq/beacon-chain.md:2661–2700).

A rejected request changes nothing.

A new builder at a reused index replaces a builder with no balance, so it adds only its amount.

From PQ a legacy deposit to a new key starts the exit of its builder at once, and keeps the credit.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-- Whether a builder deposit request passes the gates that decide its credit on a state.

The credentials carry the builder prefix, and the preregistration check passes.

Then the key is known, or the fork is PQ, or the signature of a new key is valid.

It reads no arithmetic, so a request that passes can still fail.

For example, a top-up of 1 to a known builder at balance `2^64 − 1` passes, and its add fails.

Only a successful call actually credits the amount. -/
def builderDepositAccepted (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (request : BuilderDepositRequest) : Bool :=
  isBuilderWithdrawalCredential request.withdrawalCredentials &&
    match useBuilderPreregistration state request with
    | none => false
    | some checked =>
      -- A known key is a top-up, and needs no signature.
      (findBuilderByPubkey checked gloas (depositRecordPubkey fork request.pubkey)).isSome ||
        -- From PQ a new key needs no signature.
        decide (.pq ≤ fork) ||
        -- Before PQ a new key needs a valid signature.
        match isValidBuilderDepositSignature config checks request with
        | .ok valid => valid
        | .error _ => false

/-- The nominal credit of a request on a state: its amount if accepted, else 0.

A successful call actually credits it; a failing call credits nothing. -/
def builderDepositCredit (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (request : BuilderDepositRequest) : Nat :=
  if builderDepositAccepted config checks state gloas request then request.amount.toNat else 0

/-- The sum of the nominal credits of a list of requests, each read on the state the previous left.

The sum adds each request's nominal credit before it checks whether the call fails.

So a failing request's nominal credit counts, but the requests after it do not.

For example, the top-up of 1 to a known builder at balance `2^64 − 1` gives 1 for that list alone.

It is the amount actually credited only when the whole fold succeeds (`builderDeposits_foldlM`). -/
def acceptedBuilderDepositAmount (config : Config) (checks : SignatureChecks)
    (gloas : .glamsterdam ≤ fork) :
    BeaconState preset fork → List BuilderDepositRequest → Nat
  | _, [] => 0
  | state, request :: rest =>
    builderDepositCredit config checks state gloas request +
      match processBuilderDepositRequest config checks state gloas request with
      | .ok next => acceptedBuilderDepositAmount config checks gloas next rest
      | .error _ => 0

/-- A builder deposit adds its credit to the sum of the builder balances.

The credit is the amount of an accepted request, and 0 for a rejected one. -/
theorem builderBalanceSum_processBuilderDepositRequest {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    builderBalanceSum after gloas =
      builderBalanceSum state gloas + builderDepositCredit config checks state gloas request := by
  unfold builderDepositCredit
  cases credential : isBuilderWithdrawalCredential request.withdrawalCredentials
  · rw [processBuilderDepositRequest_of_not_builder credential] at computed
    cases computed
    simp [builderDepositAccepted, credential]
  cases binding : useBuilderPreregistration state request with
  | none =>
    -- A preregistration with other credentials rejects the deposit.
    simp only [processBuilderDepositRequest, credential, Bool.true_eq_false, ↓reduceIte, binding,
      pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp [builderDepositAccepted, credential, binding]
  | some checked =>
    by_cases pq : .pq ≤ fork
    · -- From PQ every request that passes both checks is accepted, a legacy one included.
      rw [builderBalanceSum_processBuilderDepositRequest_pq pq credential binding computed]
      simp [builderDepositAccepted, credential, binding, pq]
    have before : fork < .pq := Nat.lt_of_not_le pq
    -- Before PQ the preregistration check keeps the state.
    have same : checked = state := by
      simp only [useBuilderPreregistration, pq, ↓reduceDIte, Option.some.injEq] at binding
      exact binding.symm
    subst same
    cases found : findBuilderByPubkey checked gloas request.pubkey with
    | some index =>
      rw [builderBalanceSum_processBuilderDepositRequest_known before credential found computed]
      simp [builderDepositAccepted, credential, binding, depositRecordPubkey, pq, found]
    | none =>
      cases valid : isValidBuilderDepositSignature config checks request with
      | error _ =>
        -- A signature check that fails to run fails the deposit.
        simp [processBuilderDepositRequest, credential, binding, applyBuilderDepositRequest,
          depositRecordPubkey, pq, found, valid, bind, Except.bind] at computed
      | ok verified =>
        cases verified
        · rw [processBuilderDepositRequest_of_invalid before found valid] at computed
          cases computed
          simp [builderDepositAccepted, credential, binding, depositRecordPubkey, pq, found, valid]
        · rw [builderBalanceSum_processBuilderDepositRequest_new before credential found valid
            computed]
          simp [builderDepositAccepted, credential, binding, depositRecordPubkey, pq, found, valid]

/-- A rejected builder deposit that succeeds returns its input state. -/
theorem processBuilderDepositRequest_eq_of_accepted_false {request : BuilderDepositRequest}
    (rejected : builderDepositAccepted config checks state gloas request = false)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    after = state := by
  cases credential : isBuilderWithdrawalCredential request.withdrawalCredentials
  · rw [processBuilderDepositRequest_of_not_builder credential] at computed
    exact (Except.ok.inj computed).symm
  cases binding : useBuilderPreregistration state request with
  | none =>
    simp only [processBuilderDepositRequest, credential, Bool.true_eq_false, ↓reduceIte, binding,
      pure, Except.pure, Except.ok.injEq] at computed
    exact computed.symm
  | some checked =>
    by_cases pq : .pq ≤ fork
    · simp [builderDepositAccepted, credential, binding, pq] at rejected
    have before : fork < .pq := Nat.lt_of_not_le pq
    have same : checked = state := by
      simp only [useBuilderPreregistration, pq, ↓reduceDIte, Option.some.injEq] at binding
      exact binding.symm
    subst same
    cases found : findBuilderByPubkey checked gloas request.pubkey with
    | some index =>
      simp [builderDepositAccepted, credential, binding, depositRecordPubkey, pq, found] at rejected
    | none =>
      cases valid : isValidBuilderDepositSignature config checks request with
      | error _ =>
        simp [processBuilderDepositRequest, credential, binding, applyBuilderDepositRequest,
          depositRecordPubkey, pq, found, valid, bind, Except.bind] at computed
      | ok verified =>
        cases verified
        · rw [processBuilderDepositRequest_of_invalid before found valid] at computed
          exact (Except.ok.inj computed).symm
        · simp [builderDepositAccepted, credential, binding, depositRecordPubkey, pq, found,
            valid] at rejected

/-- From PQ a request with the builder prefix that passes the preregistration check is accepted.

That holds for a new legacy key too, whose builder starts to exit at once. -/
theorem builderDepositAccepted_of_pq {request : BuilderDepositRequest}
    {checked : BeaconState preset fork} (pq : .pq ≤ fork)
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    (binding : useBuilderPreregistration state request = some checked) :
    builderDepositAccepted config checks state gloas request = true := by
  simp [builderDepositAccepted, credential, binding, pq]

/-- A successful fold of builder deposits keeps the validator balances and the pending deposits.

It raises the sum of the builder balances by exactly the sum of the accepted amounts.

Each request is classified on the state that the requests before it left. -/
theorem builderDeposits_foldlM {requests : List BuilderDepositRequest}
    (computed : requests.foldlM (processBuilderDepositRequest config checks · gloas ·) state =
      .ok after) :
    after.balances = state.balances ∧ after.pendingDeposits = state.pendingDeposits ∧
      builderBalanceSum after gloas = builderBalanceSum state gloas +
        acceptedBuilderDepositAmount config checks gloas state requests := by
  induction requests generalizing state with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl, by simp [acceptedBuilderDepositAmount]⟩
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, computed⟩ := computed
    obtain ⟨balances, pending, summed⟩ := ih computed
    -- A builder deposit writes only the builders and their registrations.
    have frame : middle.balances = state.balances ∧
        middle.pendingDeposits = state.pendingDeposits := by
      obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders first
      exact ⟨rfl, rfl⟩
    refine ⟨balances.trans frame.1, pending.trans frame.2, ?_⟩
    rw [summed, builderBalanceSum_processBuilderDepositRequest first]
    simp only [acceptedBuilderDepositAmount, first]
    omega

end EthLib.Consensus.MassConsolidation
