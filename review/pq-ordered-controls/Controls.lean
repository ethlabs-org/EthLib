module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible

/-!
# Kernel controls for the ordered pending queue across PQ

Each control says whether it is arbitrary-state or reached-run.
None of them builds a run from genesis, so none is reached-run.
-/

namespace EthLib.Consensus.PqOrderedControls

open Base

/-! ## 1. The crossing role map on concrete records -/

/-- An unslashed validator, neither signer nor registered, with the given exit and withdrawal. -/
def source (tag : UInt8) (exit withdrawable : Epoch) : Validator :=
  ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, exit,
    withdrawable⟩

/-- Arbitrary-state (constructed record): with `UD = 1 < D = 2` the crossing breaks the lower
bound. Exit 12 and withdrawal 14 become 10 and 11, and `10 + 2 ≤ 11` is false. -/
theorem crossing_lowerBound_fails (config : Config)
    (d : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = 2)
    (ud : config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY = 1) :
    upgradePqValidator 10 config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY false false
        (source 1 12 14) = .ok (source 1 10 11) ∧
      ¬ ((source 1 10 11).exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        (source 1 10 11).withdrawableEpoch.toNat) := by
  rw [d, ud]
  exact ⟨rfl, by decide⟩

/-- Arbitrary-state (constructed record): with `D = UD = 0` the crossing breaks the strict bound.
Exit and withdrawal 12 become 10 and 10, so `bound = E = 10 < 10` is false. -/
theorem crossing_strictBound_fails (config : Config)
    (d : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = 0)
    (ud : config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY = 0) :
    upgradePqValidator 10 config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY false false
        (source 1 12 12) = .ok (source 1 10 10) ∧
      (source 1 10 10).exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        (source 1 10 10).withdrawableEpoch.toNat ∧
      ¬ ((10 : Epoch).toNat < (source 1 10 10).withdrawableEpoch.toNat) := by
  rw [d, ud]
  exact ⟨rfl, by decide, by decide⟩

/-- Arbitrary-state (constructed record): with `D = 2 ≤ UD = 5` both bounds hold after crossing.
Exit 12 and withdrawal 14 become 10 and 14. -/
theorem crossing_bounds_hold (config : Config)
    (d : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = 2)
    (ud : config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY = 5) :
    upgradePqValidator 10 config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY false false
        (source 1 12 14) = .ok (source 1 10 14) ∧
      (source 1 10 14).exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        (source 1 10 14).withdrawableEpoch.toNat ∧
      (10 : Epoch).toNat < (source 1 10 14).withdrawableEpoch.toNat := by
  rw [d, ud]
  exact ⟨rfl, by decide, by decide⟩

/-! ## 2. The canonical configurations -/

/-- Arbitrary-state (constants): mainnet has `D ≤ UD`, `0 < UD` and `0 < D`. -/
theorem mainnet_delays :
    Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        Config.mainnet.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      0 < Config.mainnet.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      0 < Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  decide

/-- Arbitrary-state (constants): minimal has `D ≤ UD`, `0 < UD` and `0 < D`. -/
theorem minimal_delays :
    Config.minimal.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        Config.minimal.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      0 < Config.minimal.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      0 < Config.minimal.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  decide

/-- Arbitrary-state over runs: on mainnet every run from genesis keeps the queue ordered. -/
theorem pendingConsolidationsOrdered_mainnet {preset : Preset} {checks : SignatureChecks}
    {g x : ForkedBeaconState preset} (run : Run Config.mainnet checks g x)
    (genesis : Genesis (config := Config.mainnet) (checks := checks) g) :
    PendingConsolidationsOrdered Config.mainnet (getCurrentEpoch x.state).toNat x.state :=
  run.pendingConsolidationsOrdered genesis mainnet_delays.2.2 fun _ => mainnet_delays.1

/-- Arbitrary-state over runs: on minimal every run from genesis keeps the queue ordered. -/
theorem pendingConsolidationsOrdered_minimal {preset : Preset} {checks : SignatureChecks}
    {g x : ForkedBeaconState preset} (run : Run Config.minimal checks g x)
    (genesis : Genesis (config := Config.minimal) (checks := checks) g) :
    PendingConsolidationsOrdered Config.minimal (getCurrentEpoch x.state).toNat x.state :=
  run.pendingConsolidationsOrdered genesis minimal_delays.2.2 fun _ => minimal_delays.1

/-- Arbitrary-state over runs: on mainnet every run from genesis keeps the queue invariant. -/
theorem pendingConsolidationInvariant_mainnet {preset : Preset} {checks : SignatureChecks}
    {g x : ForkedBeaconState preset} (run : Run Config.mainnet checks g x)
    (genesis : Genesis (config := Config.mainnet) (checks := checks) g) :
    PendingConsolidationInvariant Config.mainnet x.state := fun electra =>
  run.pendingConsolidation_invariant genesis electra mainnet_delays.2.2 fun _ => mainnet_delays.1

/-- Arbitrary-state over runs: on minimal every run from genesis keeps the queue invariant. -/
theorem pendingConsolidationInvariant_minimal {preset : Preset} {checks : SignatureChecks}
    {g x : ForkedBeaconState preset} (run : Run Config.minimal checks g x)
    (genesis : Genesis (config := Config.minimal) (checks := checks) g) :
    PendingConsolidationInvariant Config.minimal x.state := fun electra =>
  run.pendingConsolidation_invariant genesis electra minimal_delays.2.2 fun _ => minimal_delays.1

/-! ## 3. A mixed queue: one inherited entry and one appended at PQ -/

/-- The consolidation target, with no exit. -/
def target : Validator :=
  ⟨⟨Vector.replicate 48 3⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- A PQ state at epoch 10: entry 0 inherited from the crossing (exit 10, withdrawal 14), entry 1
appended after PQ with exit 12 and withdrawal `12 + D = 14`, and earliest epoch 12.

Only the slot, registry, earliest consolidation epoch and queue are set; the rest is `pre`. -/
def mixedQueue (pre : BeaconState Preset.minimal .pq) : BeaconState Preset.minimal .pq :=
  { pre with
    slot := 80
    validators := .ofData #[source 1 10 14, source 2 12 14, target]
      (fun h => absurd h (by decide))
    earliestConsolidationEpoch := fun _ => 12
    pendingConsolidations := fun _ => ⟨#[⟨0, 2⟩, ⟨1, 2⟩], fun h => absurd h (by decide)⟩ }

/-- Arbitrary-state (constructed state over any `pre`): the mixed queue satisfies the whole
`PendingConsolidationsOrdered` at bound 10 with `D = 2`, so also `PendingWithdrawOrdered`. -/
theorem mixedQueue_ordered (config : Config) (d : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = 2)
    (pre : BeaconState Preset.minimal .pq) :
    PendingConsolidationsOrdered config 10 (mixedQueue pre) := by
  have epoch : getCurrentEpoch (mixedQueue pre) = 10 := by
    change (80 : UInt64) / Preset.minimal.SLOTS_PER_EPOCH = 10
    decide
  refine ⟨fun electra => ?_, fun electra => ?_⟩
  · rw [epoch, d]
    simp [mixedQueue, source, Serialization.Ssz.RootedForkList.ofData, FAR_FUTURE_EPOCH]
  · simp [mixedQueue, source, Serialization.Ssz.RootedForkList.ofData, PendingWithdrawOrdered, d]
    decide

/-! ## 4. The registry lifecycle across a reserve exit at PQ -/

section Reserve

open Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

/-- Arbitrary-state: a successful reserve exit breaks `RegistryLifecycle` whenever the exiting
validator already had a finite exit epoch other than the current epoch plus one.

The guard of the exit then holds, and the exit rewrites that assigned epoch. -/
theorem initiateReserveExit_not_registryLifecycle {forkEpoch : Epoch}
    {s t : BeaconState preset fork} {i : ValidatorIndex} {v : Validator}
    (found : s.validators.data[i.toNat]? = some v) (finite : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (notNext : v.exitEpoch ≠ getCurrentEpoch s + 1)
    (ok : PqDeposits.initiateReserveExit forkEpoch s i = .ok (t, true)) :
    ¬ RegistryLifecycle s t := by
  intro life
  unfold PqDeposits.initiateReserveExit at ok
  obtain ⟨w, read, ok⟩ := bind_ok_iff.mp ok
  obtain rfl : w = v := Option.some.inj ((getValidator_eq_ok_iff.mp read).symm.trans found)
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨next, sum, _, set, rfl, _⟩ := ok
    obtain ⟨later, laterFound, step⟩ := life.validators _ _ found
    rw [getValidator_eq_ok_iff.mp (getValidator_setValidator_self set)] at laterFound
    obtain rfl := Option.some.inj laterFound
    have kept : next = w.exitEpoch := step.exitEpoch finite
    obtain ⟨lt, eq⟩ := addChecked_ok_iff.mp sum
    apply notNext
    rw [← kept]
    apply UInt64.toNat_inj.mp
    rw [eq, toNat_add_of_lt lt]
  · cases ok

/-- Arbitrary-state: from PQ, a full withdrawal request from the credentials' address of a reserve
validator returns the state of a successful reserve exit.

This is the request step of the parent payload, not a whole block. -/
theorem processWithdrawalRequest_of_reserveExit {electra : .pectra ≤ fork} (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (full : request.amount = FULL_EXIT_REQUEST_AMOUNT)
    {position : Fin s.validators.data.size}
    (located : findValidatorByPubkey s request.validatorPubkey = some position)
    {index : ValidatorIndex} (checked : ofNatChecked position.val = .ok index)
    (credentials : (hasExecutionWithdrawalCredential s.validators.data[position] &&
      credentialAddress s.validators.data[position].withdrawalCredentials ==
        request.sourceAddress) = true)
    (exited : PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s index = .ok (t, true)) :
    processWithdrawalRequest config s electra request = .ok t := by
  have lifted : liftAccessor (liftArith (ofNatChecked position.val)) =
      (.ok index : Except TransitionError ValidatorIndex) := by
    simp [liftAccessor, liftArith, checked, Except.mapError]
  have reserve : liftAccessor (PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s index) =
      (.ok (t, true) : Except TransitionError _) := by
    simp [liftAccessor, exited, Except.mapError]
  unfold processWithdrawalRequest
  simp only [full, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, located, bind, Except.bind, lifted, credentials, Bool.not_true, pq,
    decide_true, Bool.true_and, reserve, pure, Except.pure]

/-- Arbitrary-state: the two steps together. A successful PQ withdrawal request that runs the
reserve exit of a validator with a finite exit other than the current epoch plus one breaks
`RegistryLifecycle`. This is not whole-block success. -/
theorem processWithdrawalRequest_not_registryLifecycle {electra : .pectra ≤ fork}
    (pq : .pq ≤ fork) {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (full : request.amount = FULL_EXIT_REQUEST_AMOUNT)
    {position : Fin s.validators.data.size}
    (located : findValidatorByPubkey s request.validatorPubkey = some position)
    {index : ValidatorIndex} (checked : ofNatChecked position.val = .ok index)
    (credentials : (hasExecutionWithdrawalCredential s.validators.data[position] &&
      credentialAddress s.validators.data[position].withdrawalCredentials ==
        request.sourceAddress) = true)
    (finite : s.validators.data[position].exitEpoch ≠ FAR_FUTURE_EPOCH)
    (notNext : s.validators.data[position].exitEpoch ≠ getCurrentEpoch s + 1)
    (exited : PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s index = .ok (t, true)) :
    processWithdrawalRequest config s electra request = .ok t ∧ ¬ RegistryLifecycle s t := by
  refine ⟨processWithdrawalRequest_of_reserveExit pq full located checked credentials exited, ?_⟩
  have same : index.toNat = position.val := (ofNatChecked_ok_iff.mp checked).2
  have found : s.validators.data[index.toNat]? = some s.validators.data[position] := by
    rw [same]; exact Array.getElem?_eq_getElem position.isLt
  exact initiateReserveExit_not_registryLifecycle found finite notNext exited

end Reserve

/-- The reviewer's reserve validator: compounding, unscheduled, not replaced, exit and withdrawal
14. -/
def reserveRecord : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 32000000000, false, 5, FAR_FUTURE_EPOCH, 14,
    14⟩

/-- A PQ state at epoch 10 whose only validator is `reserveRecord`, with no partial withdrawals. -/
def reserveState (pre : BeaconState Preset.minimal .pq) : BeaconState Preset.minimal .pq :=
  { pre with
    slot := 80
    validators := .ofData #[reserveRecord] (fun h => absurd h (by decide))
    pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩ }

/-- Its full withdrawal request, from the address in its credentials. -/
def reserveRequest : WithdrawalRequest :=
  ⟨Vector.replicate 20 2, ⟨Vector.replicate 48 7⟩, 0⟩

/-- Arbitrary-state (constructed state over any `pre` and any config): the reviewer's scenario.
At PQ epoch 10 the full withdrawal request of the reserve validator succeeds, writes exit and
withdrawal 11, and breaks `RegistryLifecycle`. It is the request step only, not a whole block. -/
theorem reserveScenario (config : Config) (pre : BeaconState Preset.minimal .pq) :
    ∃ t, processWithdrawalRequest config (reserveState pre) (by decide) reserveRequest = .ok t ∧
      t.validators.data[0]? =
        some { reserveRecord with exitEpoch := 11, withdrawableEpoch := 11 } ∧
      ¬ RegistryLifecycle (reserveState pre) t := by
  have epoch : getCurrentEpoch (reserveState pre) = 10 := by
    change (80 : UInt64) / Preset.minimal.SLOTS_PER_EPOCH = 10
    decide
  have exited : PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH (reserveState pre) 0 =
      .ok ((reserveState pre).putValidator 0 (Nat.zero_lt_succ 0)
        { reserveRecord with exitEpoch := 11, withdrawableEpoch := 11 }, true) := by
    unfold PqDeposits.initiateReserveExit
    rw [epoch]
    rfl
  have finite : reserveRecord.exitEpoch ≠ FAR_FUTURE_EPOCH := by decide
  have notNext : reserveRecord.exitEpoch ≠ getCurrentEpoch (reserveState pre) + 1 := by
    rw [epoch]; decide
  have located : findValidatorByPubkey (reserveState pre) reserveRequest.validatorPubkey =
      some ⟨0, Nat.zero_lt_succ 0⟩ := by
    have closed : #[reserveRecord].findFinIdx? (·.pubkey == reserveRequest.validatorPubkey) =
        some ⟨0, Nat.zero_lt_succ 0⟩ := by
      rw [Array.findFinIdx?_singleton]
      exact ite_eq_left (by decide)
    exact closed
  have checked : Uint64.ofNatChecked (⟨0, Nat.zero_lt_succ 0⟩ :
      Fin (reserveState pre).validators.data.size).val = .ok 0 := rfl
  have credentials : (hasExecutionWithdrawalCredential reserveRecord &&
      credentialAddress reserveRecord.withdrawalCredentials == reserveRequest.sourceAddress) =
        true := by
    decide
  refine ⟨_, processWithdrawalRequest_of_reserveExit (by decide) rfl located checked
    credentials exited, rfl, ?_⟩
  exact initiateReserveExit_not_registryLifecycle (i := 0) (v := reserveRecord) rfl finite
    notNext exited

/-! ## 5. The registration writers at PQ -/

section Writers

open Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

/-- Arbitrary-state helper: a present registration whose validator has an exit breaks
eligibility. -/
theorem not_eligible_of {s : BeaconState preset fork} {heze : .hegota ≤ fork}
    {r : ValidatorPQRegistration} (member : r ∈ (s.validatorPqRegistrations heze).data)
    {w : Validator} (found : s.validators.data[r.validatorIndex.toNat]? = some w)
    (finite : w.exitEpoch ≠ FAR_FUTURE_EPOCH) : ¬ RegisteredValidatorsEligible s heze := by
  intro held
  obtain ⟨v, read, far, -⟩ := held r member
  rw [found] at read
  obtain rfl := Option.some.inj read
  exact finite far

/-- Arbitrary-state: from PQ, an exit keeps every registration, keeps the slot, and changes no
other validator. -/
theorem initiateValidatorExit_frame (pq : .pq ≤ fork) {heze : .hegota ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) :
    t.validatorPqRegistrations heze = s.validatorPqRegistrations heze ∧ t.slot = s.slot ∧
      ∀ k, k ≠ index.toNat → t.validators.data[k]? = s.validators.data[k]? := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨?_, rfl, fun k other => ?_⟩
  · change (if .pq ≤ fork then s.validatorPqRegistrations heze else _) = _
    rw [ite_eq_left pq]
  · simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm other]

/-- Arbitrary-state: from PQ, with a positive withdrawal delay, an exit of a validator with no
exit keeps its registration and gives it a finite exit epoch. -/
theorem initiateValidatorExit_keeps_registration (pq : .pq ≤ fork) {heze : .hegota ≤ fork}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {s t : BeaconState preset fork} {r : ValidatorPQRegistration} {v : Validator}
    (member : r ∈ (s.validatorPqRegistrations heze).data)
    (found : s.validators.data[r.validatorIndex.toNat]? = some v)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH)
    (ok : initiateValidatorExit config s r.validatorIndex = .ok t) :
    r ∈ (t.validatorPqRegistrations heze).data ∧
      ∃ w, t.validators.data[r.validatorIndex.toNat]? = some w ∧
        w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.slashed = v.slashed := by
  have kept := (initiateValidatorExit_frame pq (heze := heze) ok).1
  refine ⟨kept ▸ member, ?_⟩
  obtain ⟨u, read, ⟨started, _⟩ | ⟨_, queued, e, _, queue, sum, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · obtain rfl : u = v := Option.some.inj ((getValidator_eq_ok_iff.mp read).symm.trans found)
    exact absurd far started
  obtain rfl : u = v := Option.some.inj ((getValidator_eq_ok_iff.mp read).symm.trans found)
  refine ⟨_, getValidator_eq_ok_iff.mp (getValidator_setValidator_self set), ?_, rfl⟩
  intro atFar
  have bound := (addChecked_ok_iff.mp sum).1
  have farNat : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
  change e = FAR_FUTURE_EPOCH at atFar
  rw [atFar, farNat] at bound
  omega

/-- Arbitrary-state: from PQ, an exit of a registered validator with no exit breaks
`RegisteredValidatorsEligible`. -/
theorem initiateValidatorExit_not_eligible (pq : .pq ≤ fork) {heze : .hegota ≤ fork}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {s t : BeaconState preset fork} {r : ValidatorPQRegistration} {v : Validator}
    (member : r ∈ (s.validatorPqRegistrations heze).data)
    (found : s.validators.data[r.validatorIndex.toNat]? = some v)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH)
    (ok : initiateValidatorExit config s r.validatorIndex = .ok t) :
    ¬ RegisteredValidatorsEligible t heze := by
  obtain ⟨kept, w, read, finite, -⟩ := initiateValidatorExit_keeps_registration pq delay member
    found far ok
  exact not_eligible_of kept read finite

/-- Arbitrary-state: from PQ, with a positive withdrawal delay, a successful slashing of a
registered validator with no exit breaks `RegisteredValidatorsEligible`. -/
theorem slashValidator_not_eligible (pq : .pq ≤ fork) {heze : .hegota ≤ fork}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {s t : BeaconState preset fork} {r : ValidatorPQRegistration} {v : Validator}
    (member : r ∈ (s.validatorPqRegistrations heze).data)
    (found : s.validators.data[r.validatorIndex.toNat]? = some v)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH) {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s r.validatorIndex whistleblower = .ok t) :
    ¬ RegisteredValidatorsEligible t heze := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  obtain ⟨kept, w, read, finite, -⟩ := initiateValidatorExit_keeps_registration pq delay member
    found far run.exitedOk
  obtain rfl : run.validator = w :=
    Option.some.inj ((getValidator_eq_ok_iff.mp run.validatorOk).symm.trans read)
  obtain ⟨inside, marked⟩ := setValidator_ok run.markedOk
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.lastOk
  obtain ⟨_, last⟩ := setBalance_ok set
  rw [run.result_writes, last]
  change ¬ RegisteredValidatorsEligible run.raised heze
  rw [raised]
  change ¬ RegisteredValidatorsEligible run.lowered heze
  rw [lowered]
  change ¬ RegisteredValidatorsEligible { run.marked with slashings := run.slashings } heze
  rw [marked]
  refine not_eligible_of (r := r) kept (w := { run.validator with
    slashed := true
    withdrawableEpoch := max run.validator.withdrawableEpoch run.withdrawable }) ?_ finite
  simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]

/-- Arbitrary-state: from PQ, a valid proposer slashing of a registered proposer with no exit
breaks `RegisteredValidatorsEligible`. This is one operation of a block, not a whole block. -/
theorem processProposerSlashing_not_eligible (pq : .pq ≤ fork) {heze : .hegota ≤ fork}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {checks : SignatureChecks}
    {s t : BeaconState preset fork} {r : ValidatorPQRegistration} {v : Validator}
    (member : r ∈ (s.validatorPqRegistrations heze).data)
    (found : s.validators.data[r.validatorIndex.toNat]? = some v)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH) {slashing : ProposerSlashing fork}
    (named : slashing.signedHeader1.message.proposerIndex = r.validatorIndex)
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    ¬ RegisteredValidatorsEligible t heze := by
  have slashed := slashValidator_of_processProposerSlashing ok
  rw [named] at slashed
  exact slashValidator_not_eligible pq delay member found far slashed

/-- A registration is present and its validator has an exit. -/
def Broken (heze : .hegota ≤ fork) (r : ValidatorPQRegistration) (s : BeaconState preset fork) :
    Prop :=
  r ∈ (s.validatorPqRegistrations heze).data ∧
    ∃ w, s.validators.data[r.validatorIndex.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- A registration is present, its validator is still `v`, and the slot is `slot`. -/
def Fresh (heze : .hegota ≤ fork) (r : ValidatorPQRegistration) (v : Validator) (slot : Slot)
    (s : BeaconState preset fork) : Prop :=
  r ∈ (s.validatorPqRegistrations heze).data ∧
    s.validators.data[r.validatorIndex.toNat]? = some v ∧ s.slot = slot

/-- Arbitrary-state helper: local copy of the private
`registryLifecycle_updateRegistryEntryElectra`. -/
theorem entryLifecycle {activationEpoch : Epoch} {s t : BeaconState preset fork} {index : Nat}
    (ok : updateRegistryEntryElectra config activationEpoch s index = .ok t) :
    RegistryLifecycle s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact registryLifecycle_initiateValidatorExit exited
  split at ok
  · rename_i eligible
    rw [liftAccessor_ok] at ok
    have far := activationEpoch_of_isEligibleForActivation (Bool.and_eq_true_iff.mp eligible).2
    exact .setValidatorAt found ok ⟨fun set => absurd far set, fun _ => rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ .refl _

/-- Arbitrary-state helper: from PQ, one registry entry keeps the registrations, the slot and
every other validator. -/
theorem entryFrame (pq : .pq ≤ fork) {heze : .hegota ≤ fork} {s t : BeaconState preset fork}
    {j : Nat} (ok : updateRegistryEntryElectra config 0 s j = .ok t) :
    t.validatorPqRegistrations heze = s.validatorPqRegistrations heze ∧ t.slot = s.slot ∧
      ∀ k, k ≠ j → t.validators.data[k]? = s.validators.data[k]? := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    refine ⟨rfl, rfl, fun k other => ?_⟩
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm other]
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at ok
    obtain ⟨index, checked, exited⟩ := ok
    have same : index.toNat = j := (ofNatChecked_ok_iff.mp checked).2
    obtain ⟨regs, slot, others⟩ := initiateValidatorExit_frame pq (heze := heze) exited
    exact ⟨regs, slot, fun k other => others k (same ▸ other)⟩
  split at ok
  · rw [liftAccessor_ok] at ok
    obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
    refine ⟨rfl, rfl, fun k other => ?_⟩
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm other]
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Arbitrary-state helper: from PQ, one entry of the registry pass keeps `Broken`. -/
theorem entryBroken (pq : .pq ≤ fork) {heze : .hegota ≤ fork} {r : ValidatorPQRegistration}
    {s t : BeaconState preset fork} {j : Nat} (ok : updateRegistryEntryElectra config 0 s j = .ok t)
    (broken : Broken heze r s) : Broken heze r t := by
  obtain ⟨member, w, read, finite⟩ := broken
  obtain ⟨regs, -, -⟩ := entryFrame pq (heze := heze) ok
  obtain ⟨later, laterRead, step⟩ := (entryLifecycle ok).validators _ w read
  exact ⟨regs ▸ member, later, laterRead, (step.exitEpoch finite).symm ▸ finite⟩

/-- Arbitrary-state helper: from PQ, a registry pass over a list containing the index of a fresh
registered validator below the ejection balance leaves the registration broken. -/
theorem foldBroken (pq : .pq ≤ fork) {heze : .hegota ≤ fork}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {r : ValidatorPQRegistration} {v : Validator} {slot : Slot}
    (far : v.exitEpoch = FAR_FUTURE_EPOCH)
    (notQueue : isEligibleForActivationQueue preset fork v = false)
    (active : isActiveValidatorAtFork fork v (computeEpochAtSlot preset slot) = true)
    (low : v.effectiveBalance ≤ config.EJECTION_BALANCE) :
    ∀ (l : List Nat) (s t : BeaconState preset fork),
      l.foldlM (updateRegistryEntryElectra config 0) s = .ok t →
        (Broken heze r s → Broken heze r t) ∧
          (r.validatorIndex.toNat ∈ l → Fresh heze r v slot s → Broken heze r t) := by
  intro l
  induction l with
  | nil =>
    intro s t ok
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨id, fun absent => absurd absent List.not_mem_nil⟩
  | cons j rest ih =>
    intro s t ok
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨u, step, ok⟩ := ok
    have tail := ih u t ok
    refine ⟨fun broken => tail.1 (entryBroken pq step broken), fun member fresh => ?_⟩
    obtain ⟨registered, read, atSlot⟩ := fresh
    by_cases here : j = r.validatorIndex.toNat
    · -- The entry of the registered validator ejects it.
      subst here
      apply tail.1
      simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
      obtain ⟨x, xRead, step⟩ := step
      obtain rfl : x = v := Option.some.inj ((getValidatorAt_eq_ok_iff.mp xRead).symm.trans read)
      have epoch : getCurrentEpoch s = computeEpochAtSlot preset slot :=
        congrArg (computeEpochAtSlot preset) atSlot
      rw [ite_eq_right (by simp [notQueue]), ite_eq_left (by simp [epoch, active, low])] at step
      simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
      obtain ⟨index, checked, exited⟩ := step
      obtain rfl : index = r.validatorIndex :=
        UInt64.toNat_inj.mp (ofNatChecked_ok_iff.mp checked).2
      obtain ⟨kept, w, wRead, finite, -⟩ :=
        initiateValidatorExit_keeps_registration pq delay registered read far exited
      exact ⟨kept, w, wRead, finite⟩
    · -- Another entry keeps the registration, the validator and the slot.
      have later : r.validatorIndex.toNat ∈ rest := by
        rcases List.mem_cons.mp member with same | inside
        · exact absurd same.symm here
        · exact inside
      obtain ⟨regs, slotKept, others⟩ := entryFrame pq (heze := heze) step
      refine tail.2 later ⟨regs ▸ registered, ?_, slotKept.trans atSlot⟩
      rw [others _ (Ne.symm here)]
      exact read

/-- Arbitrary-state helper: the refill keeps the registrations and every assigned exit. -/
theorem refillKeeps {churn : Gwei} {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (ok : PqDeposits.refill config churn s electra = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations ∧
      ∀ (k : Nat) (x : Validator), s.validators.data[k]? = some x →
        x.exitEpoch ≠ FAR_FUTURE_EPOCH →
          ∃ y : Validator, t.validators.data[k]? = some y ∧ y.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  let R := fun (a b : BeaconState preset fork) =>
    b.validatorPqRegistrations = a.validatorPqRegistrations ∧
      ∀ (k : Nat) (x : Validator), a.validators.data[k]? = some x →
        x.exitEpoch ≠ FAR_FUTURE_EPOCH →
          ∃ y : Validator, b.validators.data[k]? = some y ∧ y.exitEpoch ≠ FAR_FUTURE_EPOCH
  have refl : ∀ a, R a a := fun _ => ⟨rfl, fun _ x read finite => ⟨x, read, finite⟩⟩
  have trans : ∀ {a b c}, R a b → R b c → R a c := by
    intro a b c one two
    refine ⟨two.1.trans one.1, fun k x read finite => ?_⟩
    obtain ⟨y, yRead, yFinite⟩ := one.2 k x read finite
    exact two.2 k y yRead yFinite
  unfold PqDeposits.refill at ok
  split at ok
  · cases ok
    exact refl s
  apply foldlM_ok_rel R refl trans _ ok
  intro a entry b step
  rcases entry with ⟨v, i⟩
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨index, _, ⟨_, _⟩, scheduled, rfl⟩ := step
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at scheduled
  obtain ⟨_, _, _, _, entrant, entrantRead, _, set, rfl, _⟩ := scheduled
  have written := getValidator_eq_ok_iff.mp (getValidator_setValidator_self set)
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨rfl, fun k x read finite => ?_⟩
  have entrantAt := getValidator_eq_ok_iff.mp entrantRead
  by_cases same : k = index.toNat
  · subst same
    obtain rfl : entrant = x := Option.some.inj (entrantAt.symm.trans read)
    exact ⟨_, written, finite⟩
  · refine ⟨x, ?_, finite⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact read

/-- Arbitrary-state: from PQ, with a positive withdrawal delay, `processRegistryUpdates` breaks
`RegisteredValidatorsEligible` when a registration names an active validator with no exit, at or
below the ejection balance and not eligible for the activation queue. Its pass ejects the
validator through `updateRegistryEntryElectra`, and neither the pass nor the refill removes the
registration. -/
theorem processRegistryUpdates_not_eligible (pq : .pq ≤ fork) {heze : .hegota ≤ fork}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {s t : BeaconState preset fork} {r : ValidatorPQRegistration} {v : Validator}
    (member : r ∈ (s.validatorPqRegistrations heze).data)
    (found : s.validators.data[r.validatorIndex.toNat]? = some v)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH)
    (notQueue : isEligibleForActivationQueue preset fork v = false)
    (active : isActiveValidatorAtFork fork v (getCurrentEpoch s) = true)
    (low : v.effectiveBalance ≤ config.EJECTION_BALANCE)
    (ok : processRegistryUpdates config s = .ok t) :
    ¬ RegisteredValidatorsEligible t heze := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq ok
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨kept, w, read, finite⟩ :=
    (foldBroken pq delay (heze := heze) (r := r) (slot := s.slot) far notQueue active low _ _ _
      pass).2 (List.mem_range.mpr inside) ⟨member, found, rfl⟩
  obtain ⟨regs, exits⟩ := refillKeeps refill
  obtain ⟨y, yRead, yFinite⟩ := exits _ w read finite
  exact not_eligible_of (by rw [regs]; exact kept) yRead yFinite

end Writers

#print axioms crossing_lowerBound_fails
#print axioms crossing_strictBound_fails
#print axioms crossing_bounds_hold
#print axioms mainnet_delays
#print axioms minimal_delays
#print axioms pendingConsolidationsOrdered_mainnet
#print axioms pendingConsolidationsOrdered_minimal
#print axioms pendingConsolidationInvariant_mainnet
#print axioms pendingConsolidationInvariant_minimal
#print axioms mixedQueue_ordered
#print axioms initiateReserveExit_not_registryLifecycle
#print axioms processWithdrawalRequest_of_reserveExit
#print axioms processWithdrawalRequest_not_registryLifecycle
#print axioms reserveScenario
#print axioms not_eligible_of
#print axioms initiateValidatorExit_frame
#print axioms initiateValidatorExit_keeps_registration
#print axioms initiateValidatorExit_not_eligible
#print axioms slashValidator_not_eligible
#print axioms processProposerSlashing_not_eligible
#print axioms entryLifecycle
#print axioms entryFrame
#print axioms entryBroken
#print axioms foldBroken
#print axioms refillKeeps
#print axioms processRegistryUpdates_not_eligible

end EthLib.Consensus.PqOrderedControls
