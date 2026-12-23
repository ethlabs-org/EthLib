module

public import EthLib.Consensus.Transition.Requests
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Mutators

/-!
# Proofs: the stored cap through sweep threshold requests

From Izar, a validator stores its largest effective balance, and its owner can request a new one.

Requests that succeed keep each stored value at most `MAX_EFFECTIVE_BALANCE_IZAR`.

They also keep it a whole number of increments.
-/

@[expose] public section

namespace EthLib.Consensus.IzarCapAtSweep

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}
  {izar : .izar ≤ fork} {request : SetSweepThresholdRequest}

/-! ## The outcomes of one request -/

/-- **A successful request keeps the state, or passes every check and writes one stored maximum.**

The checks give the bounds of the new value, and that the increment is not zero. -/
theorem eq_or_accepted_of_request
    (ok : processSetSweepThresholdRequest state izar request = .ok after) :
    after = state ∨
      ∃ position : Fin state.validators.data.size,
        findValidatorByPubkey state (requestPubkey request.validatorPubkey) = some position ∧
        preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
        request.threshold % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
        preset.MIN_ACTIVATION_BALANCE ≤ request.threshold ∧
        request.threshold ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
        after = state.putValidator position.val position.isLt
          { state.validators.data[position] with maxEffectiveBalance := request.threshold } := by
  unfold processSetSweepThresholdRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' first | split at ok | contradiction | (cases ok; exact .inl rfl)
  -- Every check passed, so the validator found takes the new value.
  rename_i nonzero aligned low high
  have converted := ‹liftAccessor (liftArith (ofNatChecked _)) = _›
  simp only [liftAccessor, liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at converted
  rw [liftAccessor, mapError_ok_iff] at ok
  obtain ⟨_, rfl⟩ := setValidator_ok ok
  refine .inr ⟨_, ‹_ = some _›, nonzero, by simpa using aligned, UInt64.not_lt.mp low,
    UInt64.not_lt.mp high, ?_⟩
  simp only [converted.2]

/-- A request for a key that no validator has succeeds and leaves the state as it was. -/
theorem request_eq_ok_self_of_unknown
    (unknown : findValidatorByPubkey state (requestPubkey request.validatorPubkey) = none) :
    processSetSweepThresholdRequest state izar request = .ok state := by
  simp [processSetSweepThresholdRequest, unknown, pure, Except.pure]

variable {position : Fin state.validators.data.size}

/-- **A request that fails a check succeeds and leaves the state as it was.**

The checks run in this order, so only the later ones need a balance and a nonzero increment. -/
theorem request_eq_ok_self_of_rejected
    (found : findValidatorByPubkey state (requestPubkey request.validatorPubkey) = some position)
    (small : position.val < 2 ^ 64)
    (rejected :
      isAuthorizedRequestSource fork state.validators.data[position] request.sourceAddress =
          false ∨
        state.validators.data[position].exitEpoch ≠ FAR_FUTURE_EPOCH ∨
        state.validators.data[position].maxEffectiveBalance = request.threshold ∨
        ∃ balance, getBalance state position.val.toUInt64 = .ok balance ∧
          (request.threshold < balance ∨
            preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
              (request.threshold % preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∨
                request.threshold < preset.MIN_ACTIVATION_BALANCE ∨
                preset.MAX_EFFECTIVE_BALANCE_IZAR < request.threshold))) :
    processSetSweepThresholdRequest state izar request = .ok state := by
  unfold processSetSweepThresholdRequest
  simp only [found, ofNatChecked_of_lt small, liftArith, liftAccessor, Except.mapError, bind,
    Except.bind, pure, Except.pure, beq_iff_eq]
  -- Each failed check decides its own branch, and an earlier branch returns the state too.
  rcases rejected with no | no | no | ⟨balance, read, no | ⟨nonzero, no | no | no⟩⟩ <;>
    simp only [*, Bool.false_eq_true, ite_true, ite_false, ite_self]

/-- **With a zero increment, a request that passes the earlier checks is a division by zero.**

The alignment check is the remainder of a division by the increment. -/
theorem request_eq_error_of_increment_eq_zero
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (found : findValidatorByPubkey state (requestPubkey request.validatorPubkey) = some position)
    (small : position.val < 2 ^ 64)
    (authorized :
      isAuthorizedRequestSource fork state.validators.data[position] request.sourceAddress = true)
    (staying : state.validators.data[position].exitEpoch = FAR_FUTURE_EPOCH)
    (changes : state.validators.data[position].maxEffectiveBalance ≠ request.threshold)
    {balance : Gwei} (read : getBalance state position.val.toUInt64 = .ok balance)
    (covered : balance ≤ request.threshold) :
    processSetSweepThresholdRequest state izar request =
      .error (.accessor (.arith .divisionByZero)) := by
  unfold processSetSweepThresholdRequest
  simp only [found, ofNatChecked_of_lt small, read, liftArith, liftAccessor, Except.mapError, bind,
    Except.bind, authorized, staying, beq_iff_eq, changes, UInt64.not_lt.mpr covered, zero, throw,
    throwThe, MonadExceptOf.throw, ite_true, ite_false]

/-- With a zero increment, a successful request leaves the state as it was. -/
theorem eq_of_request_of_increment_eq_zero (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (ok : processSetSweepThresholdRequest state izar request = .ok after) : after = state := by
  obtain same | ⟨_, _, nonzero, _⟩ := eq_or_accepted_of_request ok
  · exact same
  · exact absurd zero nonzero

/-! ## The stored maximum of every validator -/

/-- **A successful request keeps every stored maximum bounded and a whole number of increments.** -/
theorem bounded_and_aligned_of_request
    (bounded : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (aligned : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (ok : processSetSweepThresholdRequest state izar request = .ok after) :
    (∀ v ∈ after.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) ∧
      ∀ v ∈ after.validators.data,
        v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  obtain rfl | ⟨position, -, -, whole, -, high, rfl⟩ := eq_or_accepted_of_request ok
  · exact ⟨bounded, aligned⟩
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    -- A member after the write is an old member or the validator written.
    constructor <;> intro v member <;> obtain old | rfl := Array.mem_or_eq_of_mem_set member
    · exact bounded v old
    · exact high
    · exact aligned v old
    · exact whole

/-- **A successful sequence of requests keeps both facts for every validator.** -/
theorem bounded_and_aligned_of_requests {requests : List SetSweepThresholdRequest}
    (bounded : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (aligned : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (ok : requests.foldlM (processSetSweepThresholdRequest · izar ·) state = .ok after) :
    (∀ v ∈ after.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) ∧
      ∀ v ∈ after.validators.data,
        v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  induction requests generalizing state with
  | nil =>
    cases ok
    exact ⟨bounded, aligned⟩
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, others⟩ := ok
    obtain ⟨bounded, aligned⟩ := bounded_and_aligned_of_request bounded aligned first
    exact ih bounded aligned others

end EthLib.Consensus.IzarCapAtSweep
