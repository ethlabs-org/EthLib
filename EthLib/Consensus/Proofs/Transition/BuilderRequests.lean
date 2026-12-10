module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.BuilderRequests

/-!
# Proofs: the deposits and exits of builders

These proofs state what a builder deposit and a builder exit request do to the registry of builders.

A deposit adds its amount to the sum of the builder balances, or changes nothing.

It adds the amount only when its credentials carry the builder prefix.

It then adds it when its key is known and the deposit is accepted.

Before PQ a new key needs a valid signature.

From PQ a binding with different credentials rejects the deposit.

A new PQ builder stays active if its XMSS key is already registered to it or can be registered.
Otherwise the deposit starts its exit.

An exit request either changes nothing, or starts the exit of one builder.

It starts the exit only when that builder is active, the address is its own and it owes nothing.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-- The sum of the balances of the builders, on natural numbers. -/
def builderBalanceSum (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) : Nat :=
  ((state.builders gloas).data.toList.map (·.balance.toNat)).sum

/-- A deposit without the builder prefix changes nothing. -/
theorem processBuilderDepositRequest_of_not_builder {request : BuilderDepositRequest}
    (other : isBuilderWithdrawalCredential request.withdrawalCredentials = false) :
    processBuilderDepositRequest config checks state gloas request = .ok state := by
  simp [processBuilderDepositRequest, other, pure, Except.pure]

/-- A new builder takes the index of a builder only if that builder may give it up.

That builder is withdrawable in the current epoch, with no balance left. -/
theorem isReusableBuilder_of_getIndexForNewBuilder_lt
    (inside : getIndexForNewBuilder state gloas < (state.builders gloas).data.size) :
    isReusableBuilder (getCurrentEpoch state)
      (state.builders gloas).data[getIndexForNewBuilder state gloas] = true := by
  unfold getIndexForNewBuilder at inside ⊢
  cases found : (state.builders gloas).data.findIdx? (isReusableBuilder (getCurrentEpoch state))
    with
  | none => simp [found] at inside
  | some index =>
    simp only [found, Option.getD_some]
    exact (Array.findIdx?_eq_some_iff_getElem.mp found).2.1

/-- Replacing an element of a list of natural numbers changes the sum by the difference. -/
theorem sum_set_add {l : List Nat} {i : Nat} (inside : i < l.length) (x : Nat) :
    (l.set i x).sum + l[i] = l.sum + x := by
  induction l generalizing i with
  | nil => simp at inside
  | cons head tail ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih (i := i) (by simpa using inside)
      omega

/-- Setting a builder changes the sum of balances by the difference of the two balances. -/
theorem builderBalanceSum_putBuilder {index : Nat} {builder : Builder}
    (inside : index < (state.builders gloas).data.size) :
    builderBalanceSum (state.putBuilder gloas index inside builder) gloas +
        ((state.builders gloas).data[index]).balance.toNat =
      builderBalanceSum state gloas + builder.balance.toNat := by
  unfold builderBalanceSum BeaconState.putBuilder
  simp only [Array.toList_set, List.map_set]
  have := sum_set_add (l := (state.builders gloas).data.toList.map (·.balance.toNat))
    (i := index) (by simpa using inside) builder.balance.toNat
  simpa using this

private theorem builderBalanceSum_applyBuilderDepositRequest_known {request : BuilderDepositRequest}
    {xmss : Bool} {key : Vector UInt8 36}
    {index : Fin (state.builders gloas).data.size}
    (found : findBuilderByPubkey state gloas request.pubkey = some index)
    (computed : applyBuilderDepositRequest config checks state gloas request xmss key = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + request.amount.toNat := by
  simp only [applyBuilderDepositRequest, found] at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  -- Both branches end by adding the amount to the balance of the builder at the position.
  have added : ∃ balance : Gwei, balance.toNat =
      ((state.builders gloas).data[index]).balance.toNat + request.amount.toNat ∧
      ∃ builder : Builder, builder.balance = balance ∧
        after = state.putBuilder gloas index index.isLt builder := by
    split at computed
    all_goals
      obtain ⟨withdrawableEpoch, -, rest⟩ := bind_ok_iff.mp computed
      obtain ⟨balance, summed, kept⟩ := bind_ok_iff.mp rest
      rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at summed
      exact ⟨balance, summed.2, _, rfl, (Except.ok.inj kept).symm⟩
  obtain ⟨balance, summed, builder, rfl, rfl⟩ := added
  have := builderBalanceSum_putBuilder (state := state) (gloas := gloas) (builder := builder)
    index.isLt
  rw [Fin.getElem_fin] at summed
  omega

/-- A pre-PQ deposit to a known key adds its amount to the sum of the builder balances. -/
theorem builderBalanceSum_processBuilderDepositRequest_known {request : BuilderDepositRequest}
    {index : Fin (state.builders gloas).data.size}
    (before : fork < .pq)
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    (found : findBuilderByPubkey state gloas request.pubkey = some index)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + request.amount.toNat := by
  have prePq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  simp only [processBuilderDepositRequest, credential, Bool.true_eq_false,
    consumeBuilderDepositBinding, prePq, ↓reduceDIte, ↓reduceIte] at computed
  exact builderBalanceSum_applyBuilderDepositRequest_known found computed

/-- Registering a builder adds its amount to the sum of the builder balances.

A reused index held a builder with no balance, so nothing else changes the sum. -/
theorem builderBalanceSum_addBuilderToRegistry {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + amount.toNat := by
  simp only [addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · rename_i inside
    cases computed
    have reusable := isReusableBuilder_of_getIndexForNewBuilder_lt inside
    have empty : ((state.builders gloas).data[getIndexForNewBuilder state gloas]).balance = 0 := by
      simp only [isReusableBuilder, Bool.and_eq_true, beq_iff_eq] at reusable
      exact reusable.2
    have := builderBalanceSum_putBuilder (state := state) (gloas := gloas)
      (builder := ⟨pubkey, version, executionAddress, amount, computeEpochAtSlot preset slot,
        FAR_FUTURE_EPOCH⟩) inside
    rw [empty] at this
    simpa using this
  · cases computed
    simp [builderBalanceSum]

private theorem initiateBuilderExit_pq_putBuilder {pq : .pq ≤ fork} {index : BuilderIndex}
    (computed : initiateBuilderExit config state gloas index = .ok after) :
    ∃ (inside : index.toNat < (state.builders gloas).data.size) (withdrawableEpoch : Epoch),
      after = state.putBuilder gloas index.toNat inside
        { (state.builders gloas).data[index.toNat] with withdrawableEpoch } := by
  obtain ⟨inside, _, writer⟩ := initiateBuilderExit_eq_ok_iff.mp computed
  -- The PQ exit writes the epoch without removing any registration.
  have kept : removeBuilderPqRegistration state (state.builders gloas).data[index.toNat].pubkey =
      state := by simp [removeBuilderPqRegistration, pq]
  refine ⟨inside, getCurrentEpoch state + config.MIN_BUILDER_WITHDRAWABILITY_DELAY, ?_⟩
  simpa only [kept] using writer

private theorem builderBalanceSum_initiateBuilderExit_pq {pq : .pq ≤ fork}
    {index : BuilderIndex} (computed : initiateBuilderExit config state gloas index = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas := by
  obtain ⟨inside, withdrawableEpoch, rfl⟩ := initiateBuilderExit_pq_putBuilder (pq := pq) computed
  have sum := builderBalanceSum_putBuilder (state := state) (gloas := gloas)
    (builder := { (state.builders gloas).data[index.toNat] with withdrawableEpoch }) inside
  exact Nat.add_right_cancel sum

/-- A PQ deposit adds its amount if the prefix and binding checks pass and the update succeeds. -/
theorem builderBalanceSum_processBuilderDepositRequest_pq {request : BuilderDepositRequest}
    {checked : BeaconState preset fork} (pq : .pq ≤ fork)
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    (binding : consumeBuilderDepositBinding state request
      ((Vector.ofFn fun i : Fin 12 => request.pubkey.bytes[i.val]) == Vector.replicate 12 0)
      (Vector.ofFn fun i => request.pubkey.bytes[i.val + 12]) = some checked)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + request.amount.toNat := by
  simp only [processBuilderDepositRequest, credential, Bool.true_eq_false, ↓reduceIte,
    binding] at computed
  -- Consuming a binding changes only the preregistrations.
  have unchanged : builderBalanceSum checked gloas = builderBalanceSum state gloas := by
    unfold consumeBuilderDepositBinding at binding
    dsimp only at binding
    repeat' split at binding
    all_goals cases binding <;> rfl
  rw [← unchanged]
  cases found : findBuilderByPubkey checked gloas request.pubkey with
  | some index => exact builderBalanceSum_applyBuilderDepositRequest_known found computed
  | none =>
    simp only [applyBuilderDepositRequest, found, pq, ↓reduceDIte] at computed
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
    rw [← builderBalanceSum_addBuilderToRegistry addedOk]
    -- Either record the XMSS key or schedule an exit without changing its deposit.
    repeat' split at computed
    all_goals first
      | exact builderBalanceSum_initiateBuilderExit_pq (pq := pq) (liftAccessor_ok.mp computed)
      | cases computed; rfl

/-- A PQ deposit with credentials that differ from its XMSS binding changes nothing. -/
theorem processBuilderDepositRequest_of_binding_mismatch {request : BuilderDepositRequest}
    {key : Vector UInt8 36} {binding : BuilderPreregistration}
    (pq : .pq ≤ fork)
    (xmss : (Vector.ofFn fun i : Fin 12 => request.pubkey.bytes[i.val]) = Vector.replicate 12 0)
    (keyEq : (Vector.ofFn fun i => request.pubkey.bytes[i.val + 12]) = key)
    (found : (state.builderPreregistrations pq).data.find? (·.pubkey == key) = some binding)
    (mismatch : binding.withdrawalCredentials ≠ request.withdrawalCredentials) :
    processBuilderDepositRequest config checks state gloas request = .ok state := by
  by_cases credential : isBuilderWithdrawalCredential request.withdrawalCredentials = false
  · exact processBuilderDepositRequest_of_not_builder credential
  · simp [processBuilderDepositRequest, credential, consumeBuilderDepositBinding, pq, xmss, keyEq,
      found, mismatch, pure, Except.pure]

/-- A deposit to a new key with a valid signature adds its amount to the sum of the balances. -/
theorem builderBalanceSum_processBuilderDepositRequest_new {request : BuilderDepositRequest}
    (before : fork < .pq)
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    (unknown : findBuilderByPubkey state gloas request.pubkey = none)
    (valid : isValidBuilderDepositSignature config checks request = .ok true)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + request.amount.toNat := by
  have prePq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  simp only [processBuilderDepositRequest, credential, unknown, valid, Bool.true_eq_false,
    consumeBuilderDepositBinding, applyBuilderDepositRequest,
    prePq, ↓reduceDIte, ↓reduceIte, bind, Except.bind] at computed
  exact builderBalanceSum_addBuilderToRegistry computed

/-- Before PQ a deposit to a new key with an invalid signature changes nothing. -/
theorem processBuilderDepositRequest_of_invalid {request : BuilderDepositRequest}
    (before : fork < .pq)
    (unknown : findBuilderByPubkey state gloas request.pubkey = none)
    (invalid : isValidBuilderDepositSignature config checks request = .ok false) :
    processBuilderDepositRequest config checks state gloas request = .ok state := by
  have prePq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  simp only [processBuilderDepositRequest, consumeBuilderDepositBinding, applyBuilderDepositRequest,
    unknown, invalid, prePq, ↓reduceDIte, bind, Except.bind]
  split <;> rfl

/-- An exit request changes nothing, or starts the exit of the builder with its key.

That builder is active, its address sent the request, and it owes nothing. -/
theorem processBuilderExitRequest_cases {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    after = state ∨ ∃ index, findBuilderByPubkey state gloas request.pubkey = some index ∧
      isActiveBuilder state gloas index.val.toUInt64 = .ok true ∧
      ((state.builders gloas).data[index]).executionAddress = request.sourceAddress ∧
      getPendingBalanceToWithdrawForBuilder state gloas index.val.toUInt64 = .ok 0 ∧
      initiateBuilderExit config state gloas index.val.toUInt64 = .ok after := by
  unfold processBuilderExitRequest at computed
  cases found : findBuilderByPubkey state gloas request.pubkey with
  | none =>
    simp only [found] at computed
    exact .inl (Except.ok.inj computed).symm
  | some index =>
    simp only [found] at computed
    obtain ⟨builderIndex, checked, computed⟩ := bind_ok_iff.mp computed
    rw [liftAccessor_ok, liftArith, mapError_ok_iff] at checked
    have small := (ofNatChecked_ok_iff.mp checked).1
    rw [ofNatChecked_of_lt small, Except.ok.injEq] at checked
    subst builderIndex
    obtain ⟨active, isActive, rest⟩ := bind_ok_iff.mp computed
    rw [liftAccessor_ok] at isActive
    split at rest
    · split at rest
      · rename_i activeTrue address
        obtain ⟨pending, isPending, rest⟩ := bind_ok_iff.mp rest
        rw [liftAccessor_ok] at isPending
        split at rest
        · rename_i zero
          subst activeTrue zero
          exact .inr ⟨index, rfl, isActive, address, isPending, liftAccessor_ok.mp rest⟩
        · exact .inl (Except.ok.inj rest).symm
      · exact .inl (Except.ok.inj rest).symm
    · exact .inl (Except.ok.inj rest).symm

private theorem applyBuilderDepositRequest_registry {request : BuilderDepositRequest}
    {xmss : Bool} {key : Vector UInt8 36}
    (computed : applyBuilderDepositRequest config checks state gloas request xmss key =
      .ok after) :
    (∃ builders registrations, after =
      { state with
        builders := builders
        builderPqRegistrations := registrations }) ∧
      (state.builders gloas).data.size ≤ (after.builders gloas).data.size := by
  unfold applyBuilderDepositRequest at computed
  split at computed
  · split at computed
    · rename_i pq
      obtain ⟨index, _, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      have frame : ∃ builders, added = { state with builders } := by
        simp only [addBuilderToRegistry, bind_ok_iff] at addedOk
        obtain ⟨_, _, addedOk⟩ := addedOk
        split at addedOk <;> cases addedOk <;> exact ⟨_, rfl⟩
      have grows : (state.builders gloas).data.size ≤ (added.builders gloas).data.size := by
        simp only [addBuilderToRegistry, bind_ok_iff] at addedOk
        obtain ⟨_, _, addedOk⟩ := addedOk
        split at addedOk <;> cases addedOk <;> simp [BeaconState.putBuilder]
      -- Registration changes no balance or builder position.
      let registration : BuilderPQRegistration := ⟨request.pubkey, key⟩
      have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
      by_cases named : xmss = true
      · by_cases present : registration ∈ (added.builderPqRegistrations heze).data
        · simp [registration] at present
          simp [named, present, pure, Except.pure] at computed
          subst after
          obtain ⟨_, rfl⟩ := frame
          exact ⟨⟨_, _, rfl⟩, grows⟩
        · simp [registration] at present
          by_cases used : isBuilderXmssPubkey added heze key = true
          · simp [named, present, used] at computed
            obtain ⟨_, _, rfl⟩ := initiateBuilderExit_pq_putBuilder (pq := pq)
              (liftAccessor_ok.mp computed)
            obtain ⟨_, rfl⟩ := frame
            exact ⟨⟨_, _, rfl⟩, by simpa [BeaconState.putBuilder] using grows⟩
          · simp [named, present, used, pure, Except.pure] at computed
            subst after
            obtain ⟨_, rfl⟩ := frame
            exact ⟨⟨_, _, rfl⟩, grows⟩
      · simp [named] at computed
        obtain ⟨_, _, rfl⟩ := initiateBuilderExit_pq_putBuilder (pq := pq)
          (liftAccessor_ok.mp computed)
        obtain ⟨_, rfl⟩ := frame
        exact ⟨⟨_, _, rfl⟩, by simpa [BeaconState.putBuilder] using grows⟩
    · simp only [addBuilderToRegistry, bind, Except.bind, pure, Except.pure] at computed
      repeat' split at computed
      all_goals cases computed <;> exact ⟨⟨_, _, rfl⟩, by simp [BeaconState.putBuilder]⟩
  · simp only [bind, Except.bind, pure, Except.pure] at computed
    repeat' split at computed
    all_goals cases computed <;> exact ⟨⟨_, _, rfl⟩, by simp [BeaconState.putBuilder]⟩

private theorem processBuilderDepositRequest_registry {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    (∃ builders registrations preregistrations, after =
      { state with
        builders := builders
        builderPqRegistrations := registrations
        builderPreregistrations := preregistrations }) ∧
      (state.builders gloas).data.size ≤ (after.builders gloas).data.size := by
  unfold processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact ⟨⟨_, _, _, rfl⟩, Nat.le_refl _⟩
  dsimp only at computed
  split at computed
  · rename_i checked matched
    obtain ⟨⟨_, _, rfl⟩, grows⟩ := applyBuilderDepositRequest_registry computed
    unfold consumeBuilderDepositBinding at matched
    dsimp only at matched
    repeat' split at matched
    all_goals cases matched <;> exact ⟨⟨_, _, _, rfl⟩, grows⟩
  all_goals
    cases computed
    exact ⟨⟨_, _, _, rfl⟩, Nat.le_refl _⟩

/-- A builder deposit writes only the builder registry, key registrations and preregistrations. -/
theorem processBuilderDepositRequest_builders {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    ∃ builders registrations preregistrations, after =
      { state with
        builders := builders
        builderPqRegistrations := registrations
        builderPreregistrations := preregistrations } :=
  (processBuilderDepositRequest_registry computed).1

/-- A builder exit request changes only the registry and the PQ registrations of builders. -/
theorem processBuilderExitRequest_builders {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    ∃ builders registrations,
      after = { state with builders, builderPqRegistrations := registrations } := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact ⟨_, _, rfl⟩
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact ⟨_, _, rfl⟩

/-- A builder deposit never shrinks the registry of builders. -/
theorem processBuilderDepositRequest_buildersGrow {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size :=
  (processBuilderDepositRequest_registry computed).2

/-- A builder exit request never shrinks the registry of builders. -/
theorem processBuilderExitRequest_buildersGrow {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact Nat.le_refl _
  simp only [initiateBuilderExit, bind_ok_iff] at exited
  obtain ⟨_, _, _, _, set⟩ := exited
  obtain ⟨_, rfl⟩ := setBuilder_ok set
  simp [BeaconState.putBuilder]

/-- Registering a builder rejects its chosen position when it is at least `2^64`. -/
theorem addBuilderToRegistry_error_of_le {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (large : 2 ^ 64 ≤ getIndexForNewBuilder state gloas) :
    addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .error (.accessor (.arith .overflow)) := by
  simp [addBuilderToRegistry, liftAccessor, liftArith, ofNatChecked, ofNat?,
    Nat.not_lt.mpr large, Except.mapError, bind, Except.bind]

/-- A builder deposit with the builder prefix rejects a matching position of `2^64` or more. -/
theorem processBuilderDepositRequest_error_of_le {request : BuilderDepositRequest}
    {position : Fin (state.builders gloas).data.size}
    (before : fork < .pq)
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    (found : findBuilderByPubkey state gloas request.pubkey = some position)
    (large : 2 ^ 64 ≤ position.val) :
    processBuilderDepositRequest config checks state gloas request =
      .error (.accessor (.arith .overflow)) := by
  have prePq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  simp [processBuilderDepositRequest, consumeBuilderDepositBinding, applyBuilderDepositRequest, prePq,
    credential, found, liftAccessor, liftArith, ofNatChecked, ofNat?, Nat.not_lt.mpr large,
    Except.mapError, bind, Except.bind]

/-- A builder exit rejects a matching position of `2^64` or more before testing its activity. -/
theorem processBuilderExitRequest_error_of_le {request : BuilderExitRequest}
    {position : Fin (state.builders gloas).data.size}
    (found : findBuilderByPubkey state gloas request.pubkey = some position)
    (large : 2 ^ 64 ≤ position.val) :
    processBuilderExitRequest config state gloas request =
      .error (.accessor (.arith .overflow)) := by
  simp [processBuilderExitRequest, found, liftAccessor, liftArith, ofNatChecked,
    ofNat?, Nat.not_lt.mpr large, Except.mapError, bind, Except.bind]

/-- Before PQ a builder deposit changes only the registry of builders. -/
theorem processBuilderDepositRequest_eq {request : BuilderDepositRequest}
    (before : fork < .pq)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    ∃ builders, after = { state with builders } := by
  have prePq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  simp only [processBuilderDepositRequest, consumeBuilderDepositBinding, applyBuilderDepositRequest,
    prePq, ↓reduceDIte,
    addBuilderToRegistry, bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

end EthLib.Consensus
