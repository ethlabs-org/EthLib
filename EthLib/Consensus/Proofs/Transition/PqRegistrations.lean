module

public import EthLib.Consensus.Transition.ParentPayload
public import EthLib.Consensus.Transition.UpgradePq
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Mutators
import Mathlib.Data.List.Nodup

/-!
# Proofs: the PQ registration requests

A PQ registration request that succeeds writes only the registrations of its kind.

So the PQ registration requests of a payload write only the two lists of registrations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- From Izar a deposit request that names a legacy key leaves the state unchanged.

Every other deposit request takes the append path.

Only a successful append gives a post-state on that path. -/
theorem processDepositRequest_success_iff (electra : .pectra ≤ fork) (request : DepositRequest) :
    processDepositRequest state electra request = .ok after ↔
      let appended := fun (s : BeaconState preset fork) =>
        let recorded := recordDepositRequestsStart s request.index
        ∃ pending, appendWithinLimit (recorded.pendingDeposits electra)
            ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature,
              state.slot⟩ = .ok pending ∧
          { recorded with pendingDeposits := fun _ => pending } = after
      if .izar ≤ fork ∧ isLegacyPubkey request.pubkey.bytes = true then state = after
      else appended state := by
  have slot (s : BeaconState preset fork) :
      (recordDepositRequestsStart s request.index).slot = s.slot := by
    unfold recordDepositRequestsStart
    split <;> first | rfl | split <;> rfl
  by_cases pq : .izar ≤ fork
  · cases legacy : isLegacyPubkey request.pubkey.bytes
    · simp [processDepositRequest, pq, legacy, liftAccessor, mapError_ok_iff,
        addPendingDeposit, bind_ok_iff, pure, Except.pure, slot]
    · simp [processDepositRequest, pq, legacy, pure, Except.pure]
  · simp [processDepositRequest, pq, liftAccessor, mapError_ok_iff, addPendingDeposit,
      bind_ok_iff, pure, Except.pure, slot]

/-- **From Izar a deposit request that names a legacy key changes nothing.**

Its amount is not credited, and no deposit joins the queue.

So from Izar only deposits pending at the upgrade name a legacy key. -/
theorem processDepositRequest_of_legacy (electra : .pectra ≤ fork) (pq : .izar ≤ fork)
    {request : DepositRequest} (legacy : isLegacyPubkey request.pubkey.bytes = true) :
    processDepositRequest state electra request = .ok state := by
  simp [processDepositRequest, pq, legacy, pure, Except.pure]

/-- A validator PQ registration request writes only the registrations of validators. -/
theorem processValidatorPqRegistrationRequest_eq {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    ∃ registrations, after = { state with validatorPqRegistrations := registrations } := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- A builder PQ registration request writes only the registrations of builders. -/
theorem processBuilderPqRegistrationRequest_eq {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    ∃ registrations, after = { state with builderPqRegistrations := registrations } := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- The request form names one XMSS key. -/
theorem requestPubkey_injective {a b : XMSSPubkey} (same : requestPubkey a = requestPubkey b) :
    a = b := by
  have bytes := congrArg (fun key : Cryptography.Bls.BLSPubkey => key.bytes.toList) same
  simp only [requestPubkey, Vector.toList_append] at bytes
  exact Vector.toList_inj.mp (List.append_cancel_left bytes)

/-- The request form of an XMSS key is not legacy: its first 8 bytes are the XMSS prefix. -/
theorem isLegacyPubkey_requestPubkey (key : XMSSPubkey) :
    isLegacyPubkey (requestPubkey key).bytes = false := by
  have prefixLength : XMSS_DEPOSIT_PREFIX.toList.length = 8 := by simp
  have front : (requestPubkey key).bytes.extract 0 8 = XMSS_DEPOSIT_PREFIX := by
    apply Vector.toList_inj.mp
    simp only [requestPubkey, Vector.toList_extract, Vector.toList_append, List.drop_zero]
    exact List.take_left' prefixLength
  simp only [isLegacyPubkey, front, bne_self_eq_false]

/-- The last 40 bytes of the request form are the XMSS key. -/
theorem requestXmssPubkey_requestPubkey (key : XMSSPubkey) :
    requestXmssPubkey (requestPubkey key).bytes = key := by
  have prefixLength : XMSS_DEPOSIT_PREFIX.toList.length = 8 := by simp
  apply Vector.toList_inj.mp
  simp only [requestXmssPubkey, requestPubkey, Vector.toList_extract, Vector.toList_append]
  rw [List.drop_left' prefixLength, List.take_of_length_le (by simp)]

/-- `compute_validator_deposit_pubkey` reads the XMSS key back from its request form.

It ignores the withdrawal credentials, since the request form is not legacy. -/
theorem computeValidatorDepositPubkey_requestPubkey (key : XMSSPubkey)
    (withdrawalCredentials : Bytes32) :
    computeValidatorDepositPubkey (requestPubkey key).bytes withdrawalCredentials = key := by
  simp only [computeValidatorDepositPubkey, isLegacyPubkey_requestPubkey, Bool.false_eq_true,
    ↓reduceIte, requestXmssPubkey_requestPubkey]

/-- A key that Izar derives from the BLS key of a validator without a registered key.

Its XMSS part is a Keccak-256 digest, so nobody knows a secret key for it. -/
def DerivedKey (key : Cryptography.Bls.BLSPubkey) : Prop :=
  ∃ bls : Vector UInt8 48, key = requestPubkey (computeLegacyXmssPubkey bls)

/-- The last validator found for a key has that key. -/
theorem pubkey_of_findLastValidatorByPubkey {pubkey : Cryptography.Bls.BLSPubkey}
    {position : Fin state.validators.data.size}
    (found : findLastValidatorByPubkey state pubkey = some position) :
    state.validators.data[position].pubkey = pubkey := by
  rw [findLastValidatorByPubkey, Array.findRev?_eq_find?_reverse] at found
  simpa using Array.find?_some found

/-- A late registration that takes effect, from `state` to `after`.

The first group of fields is what the request must satisfy, and the last two are the writes. -/
structure LateRegistration (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : ValidatorPQRegistrationRequest) (after : BeaconState preset fork) where
  /-- The position of the old validator, the last with the key derived from the BLS key. -/
  position : Fin state.validators.data.size
  /-- Its index. -/
  index : ValidatorIndex
  /-- Its balance, which moves. -/
  balance : Gwei
  /-- The state with that balance at zero. -/
  zeroed : BeaconState preset fork
  found : findLastValidatorByPubkey state
    (requestPubkey (computeLegacyXmssPubkey request.validatorPubkey.bytes)) = some position
  index_eq : index.toNat = position.val
  sender : state.validators.data[position].executionAddress = request.sourceAddress
  notSlashed : state.validators.data[position].slashed = false
  inTime : getCurrentEpoch state < state.validators.data[position].withdrawableEpoch
  held : getBalance state index = .ok balance
  enough : preset.MIN_ACTIVATION_BALANCE ≤ balance
  threshold : state.validators.data[position].effectiveBalance.toNat ≤
    request.sweepThreshold.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  notConsolidation : pqConsolidation request.pqData = false
  fresh : findValidatorByPubkey state (requestPubkey (pqKey request.pqData)) = none
  unqueued : ∀ d ∈ (state.pendingDeposits (Nat.le_trans (by decide) pq)).data,
    d.pubkey ≠ requestPubkey (pqKey request.pqData)
  zeroedOk : state.setBalance index 0 = .ok zeroed
  queuedOk : addPendingDeposit zeroed (Nat.le_trans (by decide) pq)
    (lateRegistrationDeposit request state.validators.data[position].executionAddress balance
      state.slot) = .ok after

/-- From Izar, a validator PQ registration request changes nothing, or it is a late registration. -/
theorem processValidatorPqRegistrationRequestIzar_cases {pq : .pq ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequestIzar state pq request = .ok after) :
    after = state ∨ Nonempty (LateRegistration state pq request after) := by
  unfold processValidatorPqRegistrationRequestIzar at computed
  split at computed
  · exact .inl (by simpa [pure, Except.pure] using computed.symm)
  rename_i notConsolidation
  split at computed
  swap
  · exact .inl (by simpa [pure, Except.pure] using computed.symm)
  rename_i position found
  simp only [bind_ok_iff, liftAccessor, liftArith, mapError_ok_iff] at computed
  obtain ⟨index, indexOk, computed⟩ := computed
  split at computed
  · exact .inl (by simpa [pure, Except.pure] using computed.symm)
  rename_i notSlashed
  split at computed
  swap
  · exact .inl (by simpa [pure, Except.pure] using computed.symm)
  rename_i sender
  split at computed
  · exact .inl (by simpa [pure, Except.pure] using computed.symm)
  rename_i inTime
  simp only [bind_ok_iff, mapError_ok_iff] at computed
  obtain ⟨balance, held, threshold, product, computed⟩ := computed
  repeat' split at computed
  iterate 4 exact .inl (by simpa [pure, Except.pure] using computed.symm)
  rename_i enough reaches fresh unqueued
  replace computed := bind_ok_iff.mp (mapError_ok_iff.mp computed)
  obtain ⟨zeroed, zeroedOk, queuedOk⟩ := computed
  refine .inr ⟨⟨position, index, balance, zeroed, found, ?_, by simpa using sender,
    by simpa using notSlashed, UInt64.not_le.mp inTime, held, UInt64.not_lt.mp enough, ?_,
    by simpa using notConsolidation, by simpa [lateRegistrationDeposit] using fresh, ?_, zeroedOk,
    queuedOk⟩⟩
  · exact (Uint64.ofNatChecked_ok_iff.mp indexOk).2
  · have value := (Uint64.mulChecked_ok_iff.mp product).2
    rw [UInt16.toNat_toUInt64] at value
    exact value ▸ UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp reaches)
  · intro d member same
    apply unqueued
    simp only [Array.any_eq_true']
    exact ⟨d, member, by simp [same, lateRegistrationDeposit]⟩

/-- A late registration writes the balance of the old validator and the queue, and nothing else. -/
theorem LateRegistration.after_eq {pq : .pq ≤ fork} {request : ValidatorPQRegistrationRequest}
    (run : LateRegistration state pq request after) :
    -- The old validator is at index `i`, and `after` writes its balance to zero and the queue.
    ∃ (i : Nat) (inside : i < state.balances.data.size) (pending : PendingDeposits preset fork),
      after = { state.putBalance i inside 0 with pendingDeposits := fun _ => pending } ∧
      -- The index is the position of the run, and the balance there is the one it moves.
      i = run.position.val ∧ state.balances.data[i] = run.balance ∧
      -- The new queue is the old one with the deposit of the late registration at its end.
      pending.data = (state.pendingDeposits (Nat.le_trans (by decide) pq)).data.push
        (lateRegistrationDeposit request
          (state.validators.data[run.position]'run.position.isLt).executionAddress run.balance
          state.slot) := by
  obtain ⟨inside, zeroed⟩ := setBalance_ok run.zeroedOk
  have queued := run.queuedOk
  simp only [addPendingDeposit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at queued
  obtain ⟨pending, appended, same⟩ := queued
  have held := getBalance_eq_ok_iff.mp run.held
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at held
  refine ⟨run.index.toNat, inside, pending, ?_, run.index_eq, held, ?_⟩
  · simp only [← same, zeroed]
  rw [zeroed] at appended
  unfold appendWithinLimit at appended
  split at appended
  · cases appended
    rfl
  · cases appended

/-- From Izar, a validator PQ registration request succeeds on a registry with matching balances.

The positions of the registry fit 64 bits, and so does the largest sweep threshold. -/
theorem processValidatorPqRegistrationRequestIzar_exists_ok {pq : .pq ≤ fork}
    (request : ValidatorPQRegistrationRequest) (few : state.validators.data.size ≤ 2 ^ 64)
    (matched : state.balances.data.size = state.validators.data.size)
    (threshold : 65535 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64) :
    ∃ after, processValidatorPqRegistrationRequestIzar state pq request = .ok after := by
  unfold processValidatorPqRegistrationRequestIzar
  split
  · exact ⟨_, rfl⟩
  split
  swap
  · exact ⟨_, rfl⟩
  rename_i position _
  have small : position.val < 2 ^ 64 := Nat.lt_of_lt_of_le position.isLt few
  have index : (position.val.toUInt64).toNat = position.val := by
    simpa using Nat.mod_eq_of_lt small
  have inside : (position.val.toUInt64).toNat < state.balances.data.size := by
    rw [index, matched]; exact position.isLt
  have held : getBalance state position.val.toUInt64 =
      .ok (state.balances.data[position.val.toUInt64.toNat]'inside) :=
    getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside)
  have product :
      Uint64.mulChecked request.sweepThreshold.toUInt64 preset.EFFECTIVE_BALANCE_INCREMENT =
      .ok (request.sweepThreshold.toUInt64 * preset.EFFECTIVE_BALANCE_INCREMENT) := by
    apply Uint64.mulChecked_of_lt
    rw [UInt16.toNat_toUInt64]
    have := request.sweepThreshold.toNat_lt
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) threshold
  have set : state.setBalance position.val.toUInt64 0 = .ok (state.putBalance _ inside 0) :=
    dite_eq_left_of_eq_true (eq_true inside)
  have append := appendWithinLimit_of_fits (list := (state.putBalance _ inside 0).pendingDeposits
    (Nat.le_trans (by decide) pq)) (Serialization.Ssz.withinBound_forkLimit_none fun before =>
      absurd before (Nat.not_lt.mpr (Nat.le_trans (by decide : Fork.glamsterdam ≤ .pq) pq)))
  simp only [Uint64.ofNatChecked_of_lt small, held, product, set, addPendingDeposit,
    append, liftAccessor, liftArith,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  repeat' split
  all_goals exact ⟨_, rfl⟩

/-- From Izar, a request keeps a relation that holds across a late registration. -/
theorem processValidatorPqRegistrationRequestIzar_of
    (R : BeaconState preset fork → BeaconState preset fork → Prop) (refl : ∀ s, R s s)
    -- The fork is Izar or later.
    {pq : .pq ≤ fork}
    -- The relation holds across each late registration.
    (late : ∀ {s t : BeaconState preset fork} {request : ValidatorPQRegistrationRequest},
      LateRegistration s pq request t → R s t)
    {request : ValidatorPQRegistrationRequest}
    -- The request takes `state` to `after`.
    (computed : processValidatorPqRegistrationRequestIzar state pq request = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  rcases processValidatorPqRegistrationRequestIzar_cases computed with rfl | ⟨⟨run⟩⟩
  · exact refl _
  · exact late run

/-- A validator PQ registration request succeeds when the positions of the registry fit 64 bits. -/
private theorem processValidatorPqRegistrationRequest_exists_ok
    {heze : .hegota ≤ fork ∧ fork < .izar} (request : ValidatorPQRegistrationRequest)
    (few : state.validators.data.size ≤ 2 ^ 64) :
    ∃ after, processValidatorPqRegistrationRequest state heze request = .ok after := by
  have small : ∀ position : Fin state.validators.data.size, position.val < 2 ^ 64 :=
    fun position => Nat.lt_of_lt_of_le position.isLt few
  unfold processValidatorPqRegistrationRequest
  simp only [Uint64.ofNatChecked_of_lt (small _), liftAccessor, liftArith, Except.mapError, bind,
    Except.bind, pure, Except.pure]
  repeat' split
  all_goals exact ⟨_, rfl⟩

/-- A builder PQ registration request succeeds when the positions of the builders fit 64 bits. -/
private theorem processBuilderPqRegistrationRequest_exists_ok
    {heze : .hegota ≤ fork ∧ fork < .izar} (request : BuilderPQRegistrationRequest)
    (few : (state.builders (Nat.le_trans (by decide) heze.1)).data.size ≤ 2 ^ 64) :
    ∃ after, processBuilderPqRegistrationRequest state heze request = .ok after := by
  have small : ∀ position : Fin (state.builders (Nat.le_trans (by decide) heze.1)).data.size,
      position.val < 2 ^ 64 :=
    fun position => Nat.lt_of_lt_of_le position.isLt few
  unfold processBuilderPqRegistrationRequest
  simp only [Uint64.ofNatChecked_of_lt (small _), liftAccessor, liftArith, Except.mapError, bind,
    Except.bind, pure, Except.pure]
  repeat' split
  all_goals exact ⟨_, rfl⟩

/-- **The PQ registration requests of a payload succeed**, whatever they ask.

A request that fails a condition changes nothing. -/
theorem processParentPqRegistrations_exists_ok (requests : ExecutionRequests preset fork)
    -- The positions of the validators fit 64 bits.
    (validators : state.validators.data.size ≤ 2 ^ 64)
    -- From Gloas the positions of the builders fit 64 bits.
    (builders : ∀ gloas : .glamsterdam ≤ fork, (state.builders gloas).data.size ≤ 2 ^ 64)
    -- From Izar a request reads a balance and computes a sweep threshold.
    (late : .pq ≤ fork → state.balances.data.size = state.validators.data.size ∧
      65535 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64) :
    ∃ after, processParentPqRegistrations state requests = .ok after := by
  unfold processParentPqRegistrations
  split
  rotate_left
  · split
    swap
    · exact ⟨state, rfl⟩
    rename_i pq
    obtain ⟨matched, threshold⟩ := late pq
    simp only [← Array.foldlM_toList]
    generalize (requests.validatorPqRegistrations _).data.toList = items
    clear late builders
    induction items generalizing state with
    | nil => exact ⟨state, rfl⟩
    | cons one rest ih =>
      obtain ⟨next, ok⟩ := processValidatorPqRegistrationRequestIzar_exists_ok (pq := pq) one
        validators matched threshold
      have kept : next.validators = state.validators ∧
          next.balances.data.size = state.balances.data.size := by
        rcases processValidatorPqRegistrationRequestIzar_cases ok with rfl | ⟨⟨run⟩⟩
        · exact ⟨rfl, rfl⟩
        · obtain ⟨_, _, _, rfl, -⟩ := run.after_eq
          exact ⟨rfl, by simp [BeaconState.putBalance]⟩
      obtain ⟨after, restOk⟩ := ih (state := next) (by rw [kept.1]; exact validators)
        (by rw [kept.1, kept.2]; exact matched)
      exact ⟨after, by rw [List.foldlM_cons, ok]; exact restOk⟩
  rename_i heze
  have first : ∀ (items : List ValidatorPQRegistrationRequest) (s : BeaconState preset fork),
      s.validators = state.validators → s.builders = state.builders → ∃ after,
        items.foldlM (processValidatorPqRegistrationRequest · heze ·) s = .ok after ∧
          after.builders = state.builders := by
    intro items
    induction items with
    | nil => exact fun s _ same => ⟨s, rfl, same⟩
    | cons one rest ih =>
      intro s sameValidators sameBuilders
      obtain ⟨next, ok⟩ := processValidatorPqRegistrationRequest_exists_ok (state := s)
        (heze := heze) one (by rw [sameValidators]; exact validators)
      obtain ⟨_, written⟩ := processValidatorPqRegistrationRequest_eq ok
      obtain ⟨after, restOk, kept⟩ := ih next (by rw [written]; exact sameValidators)
        (by rw [written]; exact sameBuilders)
      exact ⟨after, by rw [List.foldlM_cons, ok]; exact restOk, kept⟩
  have second : ∀ (items : List BuilderPQRegistrationRequest) (s : BeaconState preset fork),
      s.builders = state.builders → ∃ after,
        items.foldlM (processBuilderPqRegistrationRequest · heze ·) s = .ok after := by
    intro items
    induction items with
    | nil => exact fun s _ => ⟨s, rfl⟩
    | cons one rest ih =>
      intro s same
      obtain ⟨next, ok⟩ := processBuilderPqRegistrationRequest_exists_ok (state := s)
        (heze := heze) one (by rw [same]; exact builders _)
      obtain ⟨_, written⟩ := processBuilderPqRegistrationRequest_eq ok
      obtain ⟨after, restOk⟩ := ih next (by rw [written]; exact same)
      exact ⟨after, by rw [List.foldlM_cons, ok]; exact restOk⟩
  simp only [← Array.foldlM_toList]
  obtain ⟨middle, firstOk, kept⟩ := first _ state rfl rfl
  obtain ⟨after, secondOk⟩ := second _ middle kept
  exact ⟨after, bind_ok_iff.mpr ⟨middle, firstOk, secondOk⟩⟩

/-- Before Izar the PQ registration requests of a payload write only the two lists of registrations.

From Izar a request can move a balance to the queue (`processParentPqRegistrations_of`). -/
theorem processParentPqRegistrations_eq (before : fork < .pq)
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after) :
    ∃ validatorRegistrations builderRegistrations, after = { state with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations } := by
  -- The writes of the registrations form a frame that each request keeps.
  let Writes : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ v b, t = { s with validatorPqRegistrations := v, builderPqRegistrations := b }
  have refl : ∀ s, Writes s s := fun s =>
    ⟨s.validatorPqRegistrations, s.builderPqRegistrations, rfl⟩
  have trans : ∀ {s t u}, Writes s t → Writes t u → Writes s u := by
    rintro _ _ _ ⟨_, _, rfl⟩ ⟨v, b, rfl⟩
    exact ⟨v, b, rfl⟩
  unfold processParentPqRegistrations at computed
  split at computed
  · rename_i heze
    obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
    rw [← Array.foldlM_toList] at validators builders
    have first : Writes state middle := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨v, rfl⟩ := processValidatorPqRegistrationRequest_eq step
      exact ⟨v, s.builderPqRegistrations, rfl⟩) validators
    have second : Writes middle after := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨b, rfl⟩ := processBuilderPqRegistrationRequest_eq step
      exact ⟨s.validatorPqRegistrations, b, rfl⟩) builders
    exact trans first second
  · split at computed
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt before)
    · cases computed
      exact refl _

/-- The PQ registration requests of a payload keep a relation that holds across their writes.

Before Izar they write the two lists of registrations, and from Izar they are late registrations. -/
theorem processParentPqRegistrations_of
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive and transitive.
    (refl : ∀ s, R s s) (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across a write of the two lists of registrations.
    (write : ∀ s validatorRegistrations builderRegistrations, R s { s with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations })
    -- It holds across each late registration.
    (late : ∀ {pq : .pq ≤ fork} {s t : BeaconState preset fork}
      {request : ValidatorPQRegistrationRequest}, LateRegistration s pq request t → R s t)
    {requests : ExecutionRequests preset fork}
    -- The requests take `state` to `after`, and then the relation holds across them.
    (computed : processParentPqRegistrations state requests = .ok after) : R state after := by
  by_cases pq : .pq ≤ fork
  · unfold processParentPqRegistrations at computed
    rw [dite_eq_right fun heze => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt heze.2),
      dite_eq_left pq,
      ← Array.foldlM_toList] at computed
    exact foldlM_ok_rel R refl trans
      (fun _ _ _ ok => processValidatorPqRegistrationRequestIzar_of R refl late ok) computed
  · obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq (Nat.lt_of_not_le pq) computed
    exact write _ _ _

/-- A key outside a list of entries is the key of no entry, when no entry has that key. -/
private theorem key_not_mem {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β} {list : Array α}
    {item : α} (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    keys item ∉ list.toList.map keys := by
  intro mem
  obtain ⟨entry, member, same⟩ := List.mem_map.mp mem
  apply fresh
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨entry, member, by simp [same]⟩

/-- Writing an entry with a fresh key keeps the keys distinct. -/
private theorem nodup_map_set {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {index : Nat} {inside : index < list.size} {item : α}
    (distinct : (list.toList.map keys).Nodup)
    (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    ((list.set index item inside).toList.map keys).Nodup := by
  rw [Array.toList_set, List.map_set]
  exact distinct.set (key_not_mem fresh)

/-- Appending an entry with a fresh key keeps the keys distinct. -/
private theorem nodup_map_push {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {item : α} (distinct : (list.toList.map keys).Nodup)
    (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    ((list.push item).toList.map keys).Nodup := by
  rw [Array.toList_push, List.map_append, List.nodup_append]
  refine ⟨distinct, by simp, fun _ mem _ named => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at named
  exact fun equal => key_not_mem fresh (named ▸ equal ▸ mem)

/-- From Heze, the keys of the validators registered for themselves, in list order.

From spec af30c331f a consolidation's registration holds zero PQ data, so no key. -/
def validatorPqKeys (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .izar) :
    List (XMSSPubkey) :=
  ((state.validatorPqRegistrations heze).data.toList.filter
    (fun r => r.targetIndex == r.validatorIndex)).map (pqKey ·.pqData)

/-- No entry of another owner has the key of an item. -/
private theorem others_fresh {α β γ : Type} [BEq β] [LawfulBEq β] [BEq γ] [LawfulBEq γ]
    {keys : α → β} {owner : α → γ} {list : Array α} {item : α}
    (fresh : ¬(list.any fun x => owner x != owner item && keys x == keys item) = true) :
    ∀ y ∈ list, owner y ≠ owner item → keys y ≠ keys item := by
  intro y member differ same
  apply fresh
  rw [Array.any_eq_true']
  exact ⟨y, member, by simp [differ, same]⟩

/-- Writing an entry over the entry of its owner keeps the kept keys distinct.

This needs that, when the entry is kept, no kept entry of another owner has its key. -/
private theorem nodup_filter_set_others {α β γ : Type} [BEq γ] [LawfulBEq γ] {p : α → Bool}
    {keys : α → β} {owner : α → γ} {list : Array α} {found : Fin list.size} {item : α}
    (distinct : ((list.toList.filter p).map keys).Nodup) (owners : (list.toList.map owner).Nodup)
    (hit : owner list[found] = owner item)
    (fresh : p item = true → ∀ y ∈ list, owner y ≠ owner item → p y = true →
      keys y ≠ keys item) :
    (((list.set found item found.isLt).toList.filter p).map keys).Nodup := by
  -- An entry at another position has another owner.
  have other : ∀ n (inside : n < list.size), n ≠ found.val → owner list[n] ≠ owner item := by
    intro n inside apart equal
    exact apart (owners.eq_of_getElem_eq (by simp [inside]) (by simp)
      (by simp [equal.trans hit.symm]))
  rw [Array.toList_set]
  rw [List.Nodup, List.pairwise_map, List.pairwise_filter] at distinct ⊢
  rw [List.pairwise_iff_getElem] at distinct ⊢
  intro i j hi hj lt
  simp only [List.length_set, Array.length_toList] at hi hj
  simp only [List.getElem_set, Array.getElem_toList]
  split_ifs with fi fj fj
  · omega
  · intro kept keptJ same
    exact fresh kept _ (Array.getElem_mem hj) (other j hj (by omega)) keptJ same.symm
  · intro keptI kept same
    exact fresh kept _ (Array.getElem_mem hi) (other i hi (by omega)) keptI same
  · have both := distinct i j (by simpa using hi) (by simpa using hj) lt
    simp only [Array.getElem_toList] at both
    exact both

/-- Appending an entry whose owner has no entry keeps the kept keys distinct.

This needs that, when the entry is kept, no kept entry has its key. -/
private theorem nodup_filter_push_others {α β γ : Type} [BEq γ] [LawfulBEq γ] {p : α → Bool}
    {keys : α → β} {owner : α → γ} {list : Array α} {item : α}
    (distinct : ((list.toList.filter p).map keys).Nodup)
    (miss : list.findFinIdx? (fun x => owner x == owner item) = none)
    (fresh : p item = true → ∀ y ∈ list, owner y ≠ owner item → p y = true →
      keys y ≠ keys item) :
    (((list.push item).toList.filter p).map keys).Nodup := by
  rw [Array.findFinIdx?_eq_none_iff] at miss
  rw [Array.toList_push, List.filter_append, List.map_append, List.nodup_append]
  refine ⟨distinct, by cases h : p item <;> simp [List.filter, h], fun a inFirst b inSecond => ?_⟩
  obtain ⟨y, inFilter, rfl⟩ := List.mem_map.mp inFirst
  obtain ⟨member, keptY⟩ := List.mem_filter.mp inFilter
  obtain ⟨z, inSingle, rfl⟩ := List.mem_map.mp inSecond
  obtain ⟨single, kept⟩ := List.mem_filter.mp inSingle
  rw [List.mem_singleton] at single
  subst single
  have member := Array.mem_toList_iff.mp member
  exact fresh kept y member (fun equal => miss y member (by simp [equal])) keptY

/-- A validator with no assigned exit and execution credentials, at a checked index. -/
private theorem registeredAt {pos : Fin state.validators.data.size} {idx : UInt64}
    (checked : liftAccessor (liftArith (Uint64.ofNatChecked pos.val)) = .ok idx)
    (stays : (state.validators.data[pos].exitEpoch == FAR_FUTURE_EPOCH) = true)
    (compound : hasExecutionWithdrawalCredential state.validators.data[pos] = true) :
    ∃ v, state.validators.data[idx.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      hasExecutionWithdrawalCredential v = true := by
  have same := (Uint64.ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp checked))).2
  rw [same]
  exact ⟨_, Array.getElem?_eq_getElem pos.isLt, eq_of_beq stays, compound⟩

/-- **A validator PQ registration request changes nothing or writes one registration.**

The registration names the validator checked by the request.

A self-registration's key is held by no registration of another validator. -/
theorem processValidatorPqRegistrationRequest_cases {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    after = state ∨ ∃ registration : ValidatorPQRegistration,
      after = writeValidatorPqRegistration state heze registration ∧
      (∃ v, state.validators.data[registration.validatorIndex.toNat]? = some v ∧
        v.exitEpoch = FAR_FUTURE_EPOCH ∧ hasExecutionWithdrawalCredential v = true) ∧
      (registration.targetIndex = registration.validatorIndex →
        ¬((state.validatorPqRegistrations heze).data.any fun r =>
          r.validatorIndex != registration.validatorIndex &&
            pqKey r.pqData == pqKey registration.pqData) = true) := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try exact .inl rfl
  -- A self-registration: the request's key is fresh.
  · rename_i _ _ _ _ _ checked stays compound _ _ fresh
    exact .inr ⟨_, rfl, registeredAt checked stays compound, fun _ => fresh⟩
  -- A consolidation names another validator as its target.
  --
  -- After `differ` come the threshold and the active-and-not-exiting target (PR 6050).
  --
  -- Then comes the self registration of the target.
  · rename_i _ _ _ _ _ checked stays compound _ _ _ _ _ _ _ _ differ _ _ _ _
    refine .inr ⟨_, rfl, registeredAt checked stays compound, fun same => ?_⟩
    dsimp only at same
    exact absurd (by rw [same]; exact beq_self_eq_true _) differ

/-- After writing a validator's registration, each registration was there or is the written one. -/
theorem mem_writeValidatorPqRegistration {heze : .hegota ≤ fork ∧ fork < .izar}
    {registration r : ValidatorPQRegistration}
    (member : r ∈ ((writeValidatorPqRegistration state heze registration).validatorPqRegistrations
      heze).data) :
    r ∈ (state.validatorPqRegistrations heze).data ∨ r = registration := by
  unfold writeValidatorPqRegistration at member
  dsimp only at member
  split at member
  · exact Array.mem_or_eq_of_mem_set member
  · exact Array.mem_push.mp member

/-- Writing a validator's registration keeps the keys of self-registrations distinct.

A self-registration needs a key that no self-registration of another validator holds. -/
theorem writeValidatorPqRegistration_keys_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {registration : ValidatorPQRegistration}
    (distinct : (validatorPqKeys state heze).Nodup)
    (indices : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup)
    (fresh : registration.targetIndex = registration.validatorIndex →
      ∀ y ∈ (state.validatorPqRegistrations heze).data,
        y.validatorIndex ≠ registration.validatorIndex → y.targetIndex = y.validatorIndex →
          pqKey y.pqData ≠ pqKey registration.pqData) :
    (validatorPqKeys (writeValidatorPqRegistration state heze registration) heze).Nodup := by
  unfold validatorPqKeys writeValidatorPqRegistration at *
  dsimp only
  split
  · rename_i found hit
    exact nodup_filter_set_others (owner := (·.validatorIndex)) distinct indices
      (by simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1)
      fun kept y member differ keptY => fresh (by simpa using kept) y member differ
        (by simpa using keptY)
  · rename_i miss
    exact nodup_filter_push_others (owner := (·.validatorIndex)) distinct miss
      fun kept y member differ keptY => fresh (by simpa using kept) y member differ
        (by simpa using keptY)

/-- A validator PQ registration request keeps the keys of self-registrations distinct.

So, from registrations with distinct keys, no two validators come to hold the same PQ key.

A consolidation holds no key, so it is not counted. -/
theorem processValidatorPqRegistrationRequest_keys_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    (distinct : (validatorPqKeys state heze).Nodup)
    -- A validator may overwrite its own entry, so the owners must be distinct too.
    (indices : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup) :
    (validatorPqKeys after heze).Nodup := by
  obtain rfl | ⟨registration, rfl, -, fresh⟩ := processValidatorPqRegistrationRequest_cases computed
  · exact distinct
  exact writeValidatorPqRegistration_keys_nodup distinct indices fun self y member differ _ =>
    others_fresh (keys := fun r : ValidatorPQRegistration => pqKey r.pqData)
      (owner := (·.validatorIndex)) (fresh self) y member differ

/-- A builder PQ registration request keeps the registered data of builders distinct. -/
theorem processBuilderPqRegistrationRequest_data_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup) :
    ((after.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    | (refine nodup_map_set (keys := fun r : BuilderPQRegistration => r.pqData) distinct ?_
       assumption)
    | (refine nodup_map_push (keys := fun r : BuilderPQRegistration => r.pqData) distinct ?_
       assumption)

/-- Writing an entry over the entry of its owner keeps the owners distinct. -/
private theorem nodup_map_set_found {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {found : Fin list.size} {item : α} (distinct : (list.toList.map keys).Nodup)
    (hit : list.findFinIdx? (fun x => keys x == keys item) = some found) :
    ((list.set found item found.isLt).toList.map keys).Nodup := by
  have same : keys list[found] = keys item := by
    simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1
  have kept : (list.toList.map keys).set found (keys item) = list.toList.map keys := by
    apply List.ext_getElem (by simp)
    intro n _ _
    rw [List.getElem_set]
    split
    · rename_i equal
      subst equal
      simpa using same.symm
    · rfl
  rw [Array.toList_set, List.map_set, kept]
  exact distinct

/-- Appending an entry whose owner has no entry keeps the owners distinct. -/
private theorem nodup_map_push_missing {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {item : α} (distinct : (list.toList.map keys).Nodup)
    (miss : list.findFinIdx? (fun x => keys x == keys item) = none) :
    ((list.push item).toList.map keys).Nodup := by
  refine nodup_map_push distinct fun hit => ?_
  rw [Array.findFinIdx?_eq_none_iff] at miss
  obtain ⟨index, inside⟩ := Array.any_iff_exists.mp hit
  exact miss list[index] (Array.getElem_mem inside.2.2.1) inside.2.2.2

/-- The registrations after one is written: it replaces that of its owner, or joins the end. -/
def writtenRegistrations (registrations : Array ValidatorPQRegistration)
    (registration : ValidatorPQRegistration) : Array ValidatorPQRegistration :=
  match registrations.findFinIdx? (·.validatorIndex == registration.validatorIndex) with
  | some found => registrations.set found registration
  | none => registrations.push registration

/-- A written registration keeps at most one registration for each validator. -/
theorem writtenRegistrations_indices_nodup {registrations : Array ValidatorPQRegistration}
    {registration : ValidatorPQRegistration}
    (distinct : (registrations.toList.map (·.validatorIndex)).Nodup) :
    ((writtenRegistrations registrations registration).toList.map (·.validatorIndex)).Nodup := by
  unfold writtenRegistrations
  split
  · exact nodup_map_set_found (keys := fun r : ValidatorPQRegistration => r.validatorIndex)
      distinct (by assumption)
  · exact nodup_map_push_missing (keys := fun r : ValidatorPQRegistration => r.validatorIndex)
      distinct (by assumption)

/-- Writing a validator's registration keeps at most one registration for each validator. -/
theorem writeValidatorPqRegistration_indices_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {registration : ValidatorPQRegistration}
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup) :
    (((writeValidatorPqRegistration state heze registration).validatorPqRegistrations
      heze).data.toList.map (·.validatorIndex)).Nodup :=
  writtenRegistrations_indices_nodup distinct

/-- A validator PQ registration request keeps at most one registration for each validator. -/
theorem processValidatorPqRegistrationRequest_indices_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup) :
    ((after.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup := by
  obtain rfl | ⟨_, rfl, -⟩ := processValidatorPqRegistrationRequest_cases computed
  · exact distinct
  exact writeValidatorPqRegistration_indices_nodup distinct

/-- A builder PQ registration request keeps at most one registration for each builder key. -/
theorem processBuilderPqRegistrationRequest_pubkeys_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup) :
    ((after.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    | (refine nodup_map_set_found (keys := fun r : BuilderPQRegistration => r.builderPubkey)
         distinct ?_
       assumption)
    | (refine nodup_map_push_missing (keys := fun r : BuilderPQRegistration => r.builderPubkey)
         distinct ?_
       assumption)

/-- A builder PQ registration request keeps the state, or writes one entry at the slot of the state.

The entry holds the key and the data of the request (spec 621f48f1c).

It replaces the entry of the same key, or joins the end when the key has none. -/
theorem processBuilderPqRegistrationRequest_written {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    after = state ∨ ∃ registrations : Array BuilderPQRegistration,
      after = { state with builderPqRegistrations := fun _ => ⟨registrations⟩ } ∧
      ((∃ found : Fin (state.builderPqRegistrations heze).data.size,
          (state.builderPqRegistrations heze).data[found].builderPubkey = request.builderPubkey ∧
          registrations = (state.builderPqRegistrations heze).data.set found
            ⟨request.builderPubkey, request.pqData, state.slot⟩) ∨
        ((∀ r ∈ (state.builderPqRegistrations heze).data,
            r.builderPubkey ≠ request.builderPubkey) ∧
          registrations = (state.builderPqRegistrations heze).data.push
            ⟨request.builderPubkey, request.pqData, state.slot⟩)) := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals first
    | exact .inl rfl
    | (rename_i hit
       refine .inr ⟨_, rfl, .inl ⟨_, ?_, rfl⟩⟩
       simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1)
    | (rename_i miss
       refine .inr ⟨_, rfl, .inr ⟨fun r member same => ?_, rfl⟩⟩
       rw [Array.findFinIdx?_eq_none_iff] at miss
       exact miss r member (by simp [same]))

/-- Each entry that a builder PQ registration request writes holds the slot of the state.

So does the entry of an overwrite, and that of an append (spec 621f48f1c). -/
theorem processBuilderPqRegistrationRequest_slot {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after)
    {r : BuilderPQRegistration} (member : r ∈ (after.builderPqRegistrations heze).data)
    (fresh : r ∉ (state.builderPqRegistrations heze).data) : r.slot = state.slot := by
  rcases processBuilderPqRegistrationRequest_written computed with rfl | ⟨_, rfl, written⟩
  · exact absurd member fresh
  · rcases written with ⟨found, -, rfl⟩ | ⟨-, rfl⟩
    · rcases Array.mem_or_eq_of_mem_set (w := found.isLt) member with old | new
      · exact absurd old fresh
      · rw [new]
    · rcases Array.mem_push.mp member with old | new
      · exact absurd old fresh
      · rw [new]

/-- Swap-remove does one of two things.

It keeps every entry, none of which matches, or drops one matching entry and reorders the rest. -/
private theorem swapRemoveRegistration_cases {α : Type} (entries : Array α) (p : α → Bool) :
    (swapRemoveRegistration entries p = entries ∧ ∀ x ∈ entries, p x = false) ∨
      ∃ x, p x = true ∧ ((swapRemoveRegistration entries p).toList ++ [x]).Perm entries.toList := by
  unfold swapRemoveRegistration
  split
  · rename_i none
    rw [Array.findFinIdx?_eq_none_iff] at none
    exact .inl ⟨rfl, fun x mem => by simpa using none x mem⟩
  · rename_i i hit
    refine .inr ⟨entries[i], (Array.findFinIdx?_eq_some_iff.mp hit).1, ?_⟩
    have last : entries.size - 1 < entries.size := by have := i.isLt; omega
    have perm := Array.perm_iff_toList_perm.mp (Array.swap_perm i.isLt last)
    refine List.Perm.trans ?_ perm
    have nonempty : (entries.swap i.val (entries.size - 1) i.isLt last).toList ≠ [] := by
      rw [ne_eq, ← List.length_eq_zero_iff, Array.length_toList, Array.size_swap]
      have := i.isLt
      omega
    have tail : (entries.swap i.val (entries.size - 1) i.isLt last).toList.getLast nonempty =
        entries[i] := by
      rw [List.getLast_eq_getElem]
      simp
    rw [Array.toList_pop, ← tail, List.dropLast_append_getLast]

/-- Swap-remove keeps distinct keys distinct. -/
theorem swapRemoveRegistration_nodup {α β : Type} {entries : Array α} {p : α → Bool}
    {keys : α → β} (distinct : (entries.toList.map keys).Nodup) :
    ((swapRemoveRegistration entries p).toList.map keys).Nodup := by
  obtain ⟨same, _⟩ | ⟨x, _, perm⟩ := swapRemoveRegistration_cases entries p
  · rwa [same]
  have whole := (perm.map keys).nodup_iff.mpr distinct
  rw [List.map_append] at whole
  exact (List.nodup_append.mp whole).1

/-- When the keys are distinct, swap-remove by a key keeps only entries with other keys. -/
theorem mem_swapRemoveRegistration {α β : Type} [BEq β] [LawfulBEq β] {entries : Array α}
    {keys : α → β} {key : β} (distinct : (entries.toList.map keys).Nodup) {r : α}
    (member : r ∈ swapRemoveRegistration entries (keys · == key)) :
    r ∈ entries ∧ keys r ≠ key := by
  obtain ⟨same, none⟩ | ⟨x, hit, perm⟩ := swapRemoveRegistration_cases entries (keys · == key)
  · rw [same] at member
    exact ⟨member, by simpa using none r member⟩
  have inside : r ∈ entries := by
    rw [← Array.mem_toList_iff, ← perm.mem_iff]
    exact List.mem_append_left _ (Array.mem_toList_iff.mpr member)
  refine ⟨inside, fun equal => ?_⟩
  have whole := (perm.map keys).nodup_iff.mpr distinct
  rw [List.map_append] at whole
  exact (List.nodup_append.mp whole).2.2 _ (List.mem_map_of_mem (Array.mem_toList_iff.mpr member))
    _ (List.mem_singleton_self _) (by rw [equal]; exact (beq_iff_eq.mp hit).symm)

/-- Swap-remove by a key keeps every entry with another key. -/
theorem mem_swapRemoveRegistration_of_ne {α β : Type} [BEq β] [LawfulBEq β] {entries : Array α}
    {keys : α → β} {key : β} {r : α} (inside : r ∈ entries) (other : keys r ≠ key) :
    r ∈ swapRemoveRegistration entries (keys · == key) := by
  obtain ⟨same, _⟩ | ⟨x, hit, perm⟩ := swapRemoveRegistration_cases entries (keys · == key)
  · rwa [same]
  -- The removed entry has the key, so `r` is among the entries that stay.
  have moved := perm.mem_iff.mpr (Array.mem_toList_iff.mpr inside)
  rcases List.mem_append.mp moved with kept | removed
  · exact Array.mem_toList_iff.mp kept
  · rw [List.mem_singleton.mp removed] at other
    exact absurd (beq_iff_eq.mp hit) other

/-- Removing the registration of a builder key keeps the data and the owners distinct. -/
theorem removeBuilderPqRegistration_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {pubkey : Cryptography.Bls.BLSPubkey} {β : Type} {keys : BuilderPQRegistration → β}
    (distinct : ((state.builderPqRegistrations heze).data.toList.map keys).Nodup) :
    (((removeBuilderPqRegistration state pubkey).builderPqRegistrations heze).data.toList.map
      keys).Nodup :=
  swapRemoveRegistration_nodup distinct

/-- The registrations from Heze hold distinct keys and distinct owners.

For validators the key is the first 32 bytes of the data, and for builders it is all of it. -/
def PqRegistrationsDistinct (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork <
  .izar) : Prop :=
  (validatorPqKeys state heze).Nodup ∧
    ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup ∧
    ((state.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup ∧
    ((state.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup

/-- The PQ registration requests of a payload keep the keys and the owners distinct. -/
theorem processParentPqRegistrations_distinct {requests : ExecutionRequests preset fork}
    {heze : .hegota ≤ fork ∧ fork < .izar}
    (computed : processParentPqRegistrations state requests = .ok after)
    (distinct : PqRegistrationsDistinct state heze) : PqRegistrationsDistinct after heze := by
  let Keeps : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    PqRegistrationsDistinct s heze → PqRegistrationsDistinct t heze
  have refl : ∀ s, Keeps s s := fun _ => id
  have trans : ∀ {s t u}, Keeps s t → Keeps t u → Keeps s u := fun one two => two ∘ one
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : Keeps state middle := foldlM_ok_rel Keeps refl trans (fun s _ t step held => by
    obtain ⟨keys, indices, data, pubkeys⟩ := held
    obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
    exact ⟨processValidatorPqRegistrationRequest_keys_nodup step keys indices,
      processValidatorPqRegistrationRequest_indices_nodup step indices, data, pubkeys⟩) validators
  have second : Keeps middle after := foldlM_ok_rel Keeps refl trans (fun s _ t step held => by
    obtain ⟨keys, indices, data, pubkeys⟩ := held
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq step
    exact ⟨keys, indices, processBuilderPqRegistrationRequest_data_nodup step data,
      processBuilderPqRegistrationRequest_pubkeys_nodup step pubkeys⟩) builders
  exact second (first distinct)

/-- **Each registration names a validator with execution credentials.**

The validator may have started to exit since it registered.

From Heze an exit and a consolidation keep the registration. -/
def RegisteredValidatorsCredentialed (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .izar) : Prop :=
  ∀ r ∈ (state.validatorPqRegistrations heze).data, ∃ v,
    state.validators.data[r.validatorIndex.toNat]? = some v ∧
    hasExecutionWithdrawalCredential v = true

/-- The filter of the upgrade to PQ keeps each registration's validator credentialed. -/
theorem RegisteredValidatorsCredentialed.removeUnfinalizedPqRegistrations
    {pre : BeaconState preset .hegota}
    (held : RegisteredValidatorsCredentialed pre (by decide)) :
    RegisteredValidatorsCredentialed (removeUnfinalizedPqRegistrations pre) (by decide) :=
  fun r member => held r (Array.mem_filter.mp member).1

/-- A validator PQ registration request writes only a registration of a credentialed validator. -/
theorem processValidatorPqRegistrationRequest_credentialed {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    (held : RegisteredValidatorsCredentialed state heze) :
    RegisteredValidatorsCredentialed after heze := by
  obtain rfl | ⟨registration, rfl, ⟨v, found, -, compound⟩, -⟩ :=
    processValidatorPqRegistrationRequest_cases computed
  · exact held
  intro r member
  obtain old | rfl := mem_writeValidatorPqRegistration member
  · exact held r old
  · exact ⟨v, found, compound⟩

/-- The PQ registration requests of a payload keep each registration's validator credentialed. -/
theorem processParentPqRegistrations_credentialed {heze : .hegota ≤ fork ∧ fork < .izar}
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    (held : RegisteredValidatorsCredentialed state heze) :
    RegisteredValidatorsCredentialed after heze := by
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : RegisteredValidatorsCredentialed mid heze := foldlM_ok_invariant
    (RegisteredValidatorsCredentialed · heze)
    (fun _ _ _ old ok => processValidatorPqRegistrationRequest_credentialed ok old) held validators
  exact foldlM_ok_invariant (RegisteredValidatorsCredentialed · heze) (fun _ _ _ old ok => by
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact old) first builders

/-- A payload's PQ registration requests keep at most one registration for each validator. -/
theorem processParentPqRegistrations_indices_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup) :
    ((after.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup := by
  let Owners := fun s : BeaconState preset fork =>
    ((s.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : Owners mid := foldlM_ok_invariant Owners
    (fun _ _ _ old ok => processValidatorPqRegistrationRequest_indices_nodup ok old)
    distinct validators
  exact foldlM_ok_invariant Owners (fun _ _ _ old ok => by
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact old) first builders

end EthLib.Consensus
