module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Withdrawals
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.RunKeysAt

/-!
# Proofs: from PQ, a request that resolves to an exiting validator changes nothing

At pin d6491af02 each request rule looks its validator up by key, then checks its exit epoch.

`process_withdrawal_request` returns when it is not `FAR_FUTURE_EPOCH` (beacon-chain.md:2769).

`process_consolidation_request` does so for the source and for the target (:2901, :2903).

A request with one key for both may only switch that validator to compounding.

`is_valid_switch_to_compounding_request` then requires the same of it (:2837).

`process_voluntary_exit_request` returns in the same way (:2998).

All four function bodies are identical at ad64fb622.

So a request that resolves to a validator with an exit epoch leaves the state as it was.

Each theorem here says so for a call that succeeds.

A call can still fail before the exit check, as the pin raises there too.

It fails on an index of `2^64` or more, or on an overflow of the churn of consolidations.

"Resolves" means the lookup of the rule, not a match of the key.

EthLib looks a key up in the whole 48-byte field (`findValidatorByPubkey`).

The pin looks up `XMSSPubkey(pubkey[12:])` among the XMSS keys, `validator_pubkeys.index`.

`findValidatorByXmssPubkey` is that lookup.

On a registry in request form the two agree for a key that is not legacy.

A legacy key can still resolve in the pin's lookup, by its last 36 bytes.

The guard returns first all the same.

The forms with the pin's lookup cover both cases.

The lookup returns the first validator with the key.

With distinct keys (`PubkeysDistinct`) that is the validator holding it.

Along a run from genesis keys are distinct, or the upgrade derives one XMSS key from two BLS keys.

`Run.pubkeysDistinct_or_legacyKeyCollision` says so.

From PQ an exit epoch, once set, stays (`Run.registryLifecycle_of_pq`).

So along a PQ run, a later request that resolves to a validator that began to exit is a no-op.

The PQ upgrade exits each source of an applied consolidation, so that holds for each of them.

Nothing here is said about balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {state after : BeaconState preset fork}

/-- The validator at this position has an exit epoch other than `FAR_FUTURE_EPOCH`. -/
def ExitingAt (state : BeaconState preset fork) (index : Nat) : Prop :=
  ∃ validator, state.validators.data[index]? = some validator ∧
    validator.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- The pin's lookup `validator_pubkeys.index(pubkey)`: the first position with this XMSS key.

From PQ the pin's `validator.pubkey` is the XMSS key, `Validator.xmssPubkey` here. -/
def findValidatorByXmssPubkey (state : BeaconState preset fork) (pubkey : Vector UInt8 36) :
    Option (Fin state.validators.data.size) :=
  state.validators.data.findFinIdx? (·.xmssPubkey == pubkey)

/-! ## The lookups -/

/-- Two tests that agree on each element of an array find the same first position. -/
private theorem findFinIdx?_congr {α : Type} {xs : Array α} {p q : α → Bool}
    (agree : ∀ x ∈ xs, p x = q x) : xs.findFinIdx? p = xs.findFinIdx? q := by
  apply Option.ext
  intro i
  rw [Array.findFinIdx?_eq_some_iff, Array.findFinIdx?_eq_some_iff, agree _ (by simp)]
  constructor <;> rintro ⟨head, earlier⟩ <;> refine ⟨head, fun j lt => ?_⟩
  · rw [← agree _ (by simp)]
    exact earlier j lt
  · rw [agree _ (by simp)]
    exact earlier j lt

/-- From PQ, on a registry in request form, a key in request form is found by its XMSS key. -/
theorem findValidatorByPubkey_requestPubkey (pq : .pq ≤ fork) (keys : ValidatorsKeysAt state)
    (pubkey : Vector UInt8 36) :
    findValidatorByPubkey state (requestPubkey pubkey) =
      findValidatorByXmssPubkey state pubkey := by
  unfold findValidatorByPubkey findValidatorByXmssPubkey
  apply findFinIdx?_congr
  intro validator member
  have form := keys validator member
  simp only [Validator.KeysAt, pq, ↓reduceIte] at form
  rw [form]
  exact Bool.eq_iff_iff.mpr ⟨fun same => beq_iff_eq.mpr (requestPubkey_injective
    (beq_iff_eq.mp same)), fun same => beq_iff_eq.mpr (congrArg requestPubkey (beq_iff_eq.mp same))⟩

/-- From PQ, on a registry in request form, a key that is not legacy is looked up as the pin does.

The pin looks up `XMSSPubkey(pubkey[12:])` among the XMSS keys. -/
theorem findValidatorByPubkey_eq_xmss (pq : .pq ≤ fork) (keys : ValidatorsKeysAt state)
    {pubkey : BLSPubkey} (current : isLegacyPubkey pubkey.bytes = false) :
    findValidatorByPubkey state pubkey =
      findValidatorByXmssPubkey state (requestXmssPubkey pubkey.bytes) := by
  have looked := findValidatorByPubkey_requestPubkey pq keys (requestXmssPubkey pubkey.bytes)
  rwa [requestPubkey_requestXmssPubkey current] at looked

/-- With distinct keys, a key resolves to the validator that holds it.

Without `unique`, an earlier validator with the same key is found instead. -/
theorem findValidatorByPubkey_of_pubkeysDistinct (unique : PubkeysDistinct state) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    {pubkey : BLSPubkey} (keyed : validator.pubkey = pubkey) :
    (findValidatorByPubkey state pubkey).map (·.val) = some index := by
  obtain ⟨inside, atIndex⟩ := Array.getElem?_eq_some_iff.mp found
  cases located : findValidatorByPubkey state pubkey with
  | none =>
    unfold findValidatorByPubkey at located
    rw [Array.findFinIdx?_eq_none_iff] at located
    exact absurd (by simp [keyed]) (located _ (atIndex ▸ Array.getElem_mem inside))
  | some position =>
    unfold findValidatorByPubkey at located
    have held := (Array.findFinIdx?_eq_some_iff.mp located).1
    rw [beq_iff_eq] at held
    have same := unique.index_eq (Array.getElem?_eq_getElem position.isLt) found
      (by simp only [Fin.getElem_fin] at held; rw [held, keyed])
    simp [same]

/-! ## The request rules, with EthLib's lookup -/

/-- A validator with an exit epoch may not make a request. -/
private theorem canRequest_of_exiting {validator : Validator}
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    canRequest config state validator = .ok false := by
  simp [canRequest, exiting, pure, Except.pure]

/-- A validator that may make a request has no exit epoch. -/
private theorem far_of_canRequest {validator : Validator}
    (allowed : canRequest config state validator = .ok true) :
    validator.exitEpoch = FAR_FUTURE_EPOCH := by
  by_cases far : validator.exitEpoch = FAR_FUTURE_EPOCH
  · exact far
  · rw [canRequest_of_exiting far] at allowed
    cases allowed

/-- A validator that passes the check of a switch request has no exit epoch. -/
private theorem far_of_isValidSwitchToCompoundingRequest {request : ConsolidationRequest}
    {validator : Validator}
    (valid : isValidSwitchToCompoundingRequest state request validator = true) :
    validator.exitEpoch = FAR_FUTURE_EPOCH := by
  simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true, beq_iff_eq] at valid
  exact valid.2

/-- The validator that a rule reads at the position of the lookup is the exiting one. -/
private theorem exiting_of_first {pubkey : BLSPubkey} {index : Nat} {i : ValidatorIndex}
    {validator : Validator}
    (resolved : (findValidatorByPubkey state pubkey).map (·.val) = some index)
    (first : (findValidatorByPubkey state pubkey).map (·.val) = some i.toNat)
    (read : state.validators.data[i.toNat]? = some validator) (exiting : ExitingAt state index) :
    validator.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨held, found, far⟩ := exiting
  have same : i.toNat = index := Option.some.inj (first.symm.trans resolved)
  rw [same, found] at read
  obtain rfl := Option.some.inj read
  exact far

/-- **A withdrawal request that resolves to an exiting validator changes nothing.**

EthLib's lookup finds the first validator with the 48-byte key of the request.

That holds at every fork from Electra, for a call that succeeds. -/
theorem processWithdrawalRequest_unchanged_of_exiting {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} {index : Nat}
    (resolved : (findValidatorByPubkey state request.validatorPubkey).map (·.val) = some index)
    (exiting : ExitingAt state index)
    (ok : processWithdrawalRequest config state electra request = .ok after) : after = state := by
  rcases withdrawalRequest_cases ok with same | ⟨_, _, accepted, -⟩ | ⟨_, _, _, accepted, -⟩
  · exact same
  · exact absurd (far_of_canRequest accepted.allowed)
      (exiting_of_first resolved accepted.first accepted.found exiting)
  · exact absurd (far_of_canRequest accepted.allowed)
      (exiting_of_first resolved accepted.first accepted.found exiting)

/-- **A consolidation request whose source resolves to an exiting validator changes nothing.**

This includes a request with one key for both, which may only switch it to compounding.

That holds at every fork from Electra, for a call that succeeds. -/
theorem processConsolidationRequest_unchanged_of_source_exiting {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {index : Nat}
    (resolved : (findValidatorByPubkey state request.sourcePubkey).map (·.val) = some index)
    (exiting : ExitingAt state index)
    (ok : processConsolidationRequest config state electra request = .ok after) :
    after = state := by
  rcases consolidationRequest_cases ok with same | ⟨_, _, switch, -⟩ |
    ⟨_, _, _, _, accepted, -⟩
  · exact same
  · exact absurd (far_of_isValidSwitchToCompoundingRequest switch.valid)
      (exiting_of_first resolved switch.first switch.found exiting)
  · exact absurd accepted.sourceStays
      (exiting_of_first resolved accepted.sourceFirst accepted.sourceAt exiting)

/-- **A consolidation request whose target resolves to an exiting validator changes nothing.**

This includes a request with one key for both, which may only switch it to compounding.

That holds at every fork from Electra, for a call that succeeds. -/
theorem processConsolidationRequest_unchanged_of_target_exiting {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {index : Nat}
    (resolved : (findValidatorByPubkey state request.targetPubkey).map (·.val) = some index)
    (exiting : ExitingAt state index)
    (ok : processConsolidationRequest config state electra request = .ok after) :
    after = state := by
  rcases consolidationRequest_cases ok with same | ⟨_, _, switch, -⟩ |
    ⟨_, _, _, _, accepted, -⟩
  · exact same
  · rw [← switch.same] at resolved
    exact absurd (far_of_isValidSwitchToCompoundingRequest switch.valid)
      (exiting_of_first resolved switch.first switch.found exiting)
  · exact absurd accepted.targetStays
      (exiting_of_first resolved accepted.targetFirst accepted.targetAt exiting)

/-- **From PQ, an exit request that resolves to an exiting validator changes nothing.**

EthLib looks up the request form of the XMSS key of the request.

That holds for a call that succeeds. -/
theorem processVoluntaryExitRequest_unchanged_of_exiting {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest} {index : Nat}
    (resolved :
      (findValidatorByPubkey state (requestPubkey request.pubkey)).map (·.val) = some index)
    (exiting : ExitingAt state index)
    (ok : processVoluntaryExitRequest config state pq request = .ok after) : after = state := by
  obtain ⟨position, located, value⟩ := Option.map_eq_some_iff.mp resolved
  obtain ⟨validator, found, far⟩ := exiting
  have read : state.validators.data[position] = validator := by
    rw [← value, Array.getElem?_eq_getElem position.isLt] at found
    exact Option.some.inj found
  have positionFar : state.validators.data[position].exitEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [read]
    exact far
  have refused := canRequest_of_exiting (config := config) (state := state) positionFar
  unfold processVoluntaryExitRequest at ok
  simp only [located, refused, bind, Except.bind, pure, Except.pure, Bool.false_eq_true,
    ↓reduceIte] at ok
  repeat' split at ok
  all_goals first
    | exact (Except.ok.inj ok).symm
    | cases ok

/-! ## The request rules, with the pin's lookup

From PQ the rules look a key up among the XMSS keys, by its last 36 bytes.

The registry must be in request form (`ValidatorsKeysAt`).

It is along a run from genesis (`Run.validators_keysAt`). -/

/-- **From PQ, a withdrawal request that the pin resolves to an exiting validator is a no-op.**

A legacy key changes nothing by the guard; another key is looked up as EthLib does. -/
theorem processWithdrawalRequest_unchanged_of_xmss_exiting {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} {index : Nat} (pq : .pq ≤ fork) (keys : ValidatorsKeysAt state)
    (resolved : (findValidatorByXmssPubkey state
      (requestXmssPubkey request.validatorPubkey.bytes)).map (·.val) = some index)
    (exiting : ExitingAt state index)
    (ok : processWithdrawalRequest config state electra request = .ok after) : after = state := by
  cases current : isLegacyPubkey request.validatorPubkey.bytes
  · rw [← findValidatorByPubkey_eq_xmss pq keys current] at resolved
    exact processWithdrawalRequest_unchanged_of_exiting resolved exiting ok
  · rw [processWithdrawalRequest_legacy pq current] at ok
    exact (Except.ok.inj ok).symm

/-- **From PQ, a consolidation request from a source that the pin finds exiting is a no-op.** -/
theorem processConsolidationRequest_unchanged_of_xmss_source_exiting {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {index : Nat} (pq : .pq ≤ fork)
    (keys : ValidatorsKeysAt state)
    (resolved : (findValidatorByXmssPubkey state
      (requestXmssPubkey request.sourcePubkey.bytes)).map (·.val) = some index)
    (exiting : ExitingAt state index)
    (ok : processConsolidationRequest config state electra request = .ok after) :
    after = state := by
  cases sourceCurrent : isLegacyPubkey request.sourcePubkey.bytes
  · cases targetCurrent : isLegacyPubkey request.targetPubkey.bytes
    · rw [← findValidatorByPubkey_eq_xmss pq keys sourceCurrent] at resolved
      exact processConsolidationRequest_unchanged_of_source_exiting resolved exiting ok
    · rw [processConsolidationRequest_legacy pq (.inr targetCurrent)] at ok
      exact (Except.ok.inj ok).symm
  · rw [processConsolidationRequest_legacy pq (.inl sourceCurrent)] at ok
    exact (Except.ok.inj ok).symm

/-- **From PQ, a consolidation request into a target that the pin finds exiting is a no-op.** -/
theorem processConsolidationRequest_unchanged_of_xmss_target_exiting {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {index : Nat} (pq : .pq ≤ fork)
    (keys : ValidatorsKeysAt state)
    (resolved : (findValidatorByXmssPubkey state
      (requestXmssPubkey request.targetPubkey.bytes)).map (·.val) = some index)
    (exiting : ExitingAt state index)
    (ok : processConsolidationRequest config state electra request = .ok after) :
    after = state := by
  cases targetCurrent : isLegacyPubkey request.targetPubkey.bytes
  · cases sourceCurrent : isLegacyPubkey request.sourcePubkey.bytes
    · rw [← findValidatorByPubkey_eq_xmss pq keys targetCurrent] at resolved
      exact processConsolidationRequest_unchanged_of_target_exiting resolved exiting ok
    · rw [processConsolidationRequest_legacy pq (.inl sourceCurrent)] at ok
      exact (Except.ok.inj ok).symm
  · rw [processConsolidationRequest_legacy pq (.inr targetCurrent)] at ok
    exact (Except.ok.inj ok).symm

/-- **From PQ, an exit request that the pin resolves to an exiting validator changes nothing.**

The request names an XMSS key, with no legacy guard. -/
theorem processVoluntaryExitRequest_unchanged_of_xmss_exiting {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest} {index : Nat} (keys : ValidatorsKeysAt state)
    (resolved : (findValidatorByXmssPubkey state request.pubkey).map (·.val) = some index)
    (exiting : ExitingAt state index)
    (ok : processVoluntaryExitRequest config state pq request = .ok after) : after = state := by
  rw [← findValidatorByPubkey_requestPubkey pq keys] at resolved
  exact processVoluntaryExitRequest_unchanged_of_exiting resolved exiting ok

/-! ## Along a run from PQ

An exit epoch, once set, stays along a run from PQ.

So a request at a later state that resolves to that position changes nothing. -/

variable {checks : SignatureChecks} {first last : ForkedBeaconState preset}

/-- From PQ, a validator that has begun to exit is still exiting at each later state of a run. -/
theorem Run.exitingAt_of_pq (run : Run config checks first last) (pq : .pq ≤ first.fork)
    {index : Nat} (exiting : ExitingAt first.state index) : ExitingAt last.state index := by
  obtain ⟨validator, found, far⟩ := exiting
  obtain ⟨later, laterFound, life⟩ :=
    (run.registryLifecycle_of_pq pq).finiteExit.validators index validator found far
  exact ⟨later, laterFound, (life.exitEpoch far).symm ▸ far⟩

/-- **Along a run from PQ, a withdrawal request resolving to an exited validator is a no-op.** -/
theorem Run.processWithdrawalRequest_unchanged_of_exited (run : Run config checks first last)
    (pq : .pq ≤ first.fork) {index : Nat} (exiting : ExitingAt first.state index)
    {electra : .pectra ≤ last.fork} {request : WithdrawalRequest}
    (resolved : (findValidatorByPubkey last.state request.validatorPubkey).map (·.val) = some index)
    {after : BeaconState preset last.fork}
    (ok : processWithdrawalRequest config last.state electra request = .ok after) :
    after = last.state :=
  processWithdrawalRequest_unchanged_of_exiting resolved (run.exitingAt_of_pq pq exiting) ok

/-- **Along a run from PQ, a consolidation request from an exited source is a no-op.** -/
theorem Run.processConsolidationRequest_unchanged_of_source_exited
    (run : Run config checks first last) (pq : .pq ≤ first.fork) {index : Nat}
    (exiting : ExitingAt first.state index) {electra : .pectra ≤ last.fork}
    {request : ConsolidationRequest}
    (resolved : (findValidatorByPubkey last.state request.sourcePubkey).map (·.val) = some index)
    {after : BeaconState preset last.fork}
    (ok : processConsolidationRequest config last.state electra request = .ok after) :
    after = last.state :=
  processConsolidationRequest_unchanged_of_source_exiting resolved
    (run.exitingAt_of_pq pq exiting) ok

/-- **Along a run from PQ, a consolidation request into an exited target is a no-op.** -/
theorem Run.processConsolidationRequest_unchanged_of_target_exited
    (run : Run config checks first last) (pq : .pq ≤ first.fork) {index : Nat}
    (exiting : ExitingAt first.state index) {electra : .pectra ≤ last.fork}
    {request : ConsolidationRequest}
    (resolved : (findValidatorByPubkey last.state request.targetPubkey).map (·.val) = some index)
    {after : BeaconState preset last.fork}
    (ok : processConsolidationRequest config last.state electra request = .ok after) :
    after = last.state :=
  processConsolidationRequest_unchanged_of_target_exiting resolved
    (run.exitingAt_of_pq pq exiting) ok

/-- **Along a run from PQ, an exit request that resolves to an exited validator is a no-op.** -/
theorem Run.processVoluntaryExitRequest_unchanged_of_exited (run : Run config checks first last)
    (pq : .pq ≤ first.fork) {index : Nat} (exiting : ExitingAt first.state index)
    {late : .pq ≤ last.fork} {request : VoluntaryExitRequest}
    (resolved :
      (findValidatorByPubkey last.state (requestPubkey request.pubkey)).map (·.val) = some index)
    {after : BeaconState preset last.fork}
    (ok : processVoluntaryExitRequest config last.state late request = .ok after) :
    after = last.state :=
  processVoluntaryExitRequest_unchanged_of_exiting resolved (run.exitingAt_of_pq pq exiting) ok

/-! ## The applied sources of the upgrade

The PQ upgrade exits each source of an applied transfer without a surviving self-registration.

A drained source exits at the fork epoch in the merge (b2ac52cef).

One that keeps a remainder exits at `min(old, F)` in `compute_validators`, as an unregistered one.

`upgradeToPq_exitingAt_of_moved` says so as `ExitingAt` the state after the upgrade.

`mem_appliedConsolidations_iff` characterises the applied pairs, `appliedConsolidations`.

So along a run from the state after the upgrade, a request for such a source changes nothing.

That covers a withdrawal, a consolidation from it or into it, a switch to compounding, and an exit.

The `_xmss_` forms take the pin's lookup.

The upgrade puts the registry in request form, and the run keeps it (`Run.forkedKeysAt`).

Nothing is claimed about the balance of such a source: a partial one keeps a remainder.

A later pending deposit can credit it (`upgradeToPq_pendingDeposit_credit_of_moved`).

Only a finite exit is read here; the exact epoch is `upgradeToPq_epochs_of_partial`'s. -/

variable {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}

/-- **A successful upgrade leaves each applied source without a self-registration exiting.**

This covers a drained source and one that keeps a remainder (b2ac52cef).

`unregistered` says no self-registration of the source survives the filters.

`MassConsolidation.Ranked.registeredAt_eq_false_of_source` gives it from distinct owners. -/
theorem upgradeToPq_exitingAt_of_moved (upgraded : upgradeToPq config pre = .ok post)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    (unregistered : MassConsolidation.Ranked.registeredAt pre source.toNat = false) :
    ExitingAt post source.toNat := by
  obtain ⟨t, member, named⟩ := List.mem_map.mp selected
  simp only [Prod.mk.injEq] at named
  obtain ⟨rfl, -⟩ := named
  obtain ⟨w, found, -, exiting⟩ :=
    MassConsolidation.Ranked.upgradeToPq_exit_of_applied upgraded member unregistered
  exact ⟨w, found, exiting⟩

/-- A run from the state after the upgrade stays from PQ, with its registry in request form. -/
private theorem Run.keysAt_of_upgradeToPq (run : Run config checks ⟨.pq, post⟩ last)
    (upgraded : upgradeToPq config pre = .ok post) :
    .pq ≤ last.fork ∧ ValidatorsKeysAt last.state := by
  have late : .pq ≤ last.fork := by
    clear upgraded
    induction run with
    | nil => exact Nat.le_refl _
    | snoc _ step ih => exact Nat.le_trans ih step.chainStep.fork_le
  exact ⟨late, (run.forkedKeysAt (fun _ => upgradeToPq_registryKeysAt upgraded) late).1⟩

/-- **After the upgrade, a withdrawal request that resolves to a moved source is a no-op.** -/
theorem Run.processWithdrawalRequest_unchanged_of_moved (run : Run config checks ⟨.pq, post⟩ last)
    (upgraded : upgradeToPq config pre = .ok post) {source target : ValidatorIndex}
    (selected : (source, target) ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    (unregistered : MassConsolidation.Ranked.registeredAt pre source.toNat = false)
    {electra : .pectra ≤ last.fork} {request : WithdrawalRequest}
    (resolved :
      (findValidatorByPubkey last.state request.validatorPubkey).map (·.val) = some source.toNat)
    {after : BeaconState preset last.fork}
    (ok : processWithdrawalRequest config last.state electra request = .ok after) :
    after = last.state :=
  run.processWithdrawalRequest_unchanged_of_exited (Nat.le_refl _)
    (upgradeToPq_exitingAt_of_moved upgraded selected unregistered) resolved ok

/-- **After the upgrade, a consolidation request from a moved source is a no-op.**

This includes a request with one key for both, which may only switch it to compounding. -/
theorem Run.processConsolidationRequest_unchanged_of_source_moved
    (run : Run config checks ⟨.pq, post⟩ last) (upgraded : upgradeToPq config pre = .ok post)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    (unregistered : MassConsolidation.Ranked.registeredAt pre source.toNat = false)
    {electra : .pectra ≤ last.fork} {request : ConsolidationRequest}
    (resolved :
      (findValidatorByPubkey last.state request.sourcePubkey).map (·.val) = some source.toNat)
    {after : BeaconState preset last.fork}
    (ok : processConsolidationRequest config last.state electra request = .ok after) :
    after = last.state :=
  run.processConsolidationRequest_unchanged_of_source_exited (Nat.le_refl _)
    (upgradeToPq_exitingAt_of_moved upgraded selected unregistered) resolved ok

/-- **After the upgrade, a consolidation request into a moved source is a no-op.**

This includes a request with one key for both, which may only switch it to compounding. -/
theorem Run.processConsolidationRequest_unchanged_of_target_moved
    (run : Run config checks ⟨.pq, post⟩ last) (upgraded : upgradeToPq config pre = .ok post)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    (unregistered : MassConsolidation.Ranked.registeredAt pre source.toNat = false)
    {electra : .pectra ≤ last.fork} {request : ConsolidationRequest}
    (resolved :
      (findValidatorByPubkey last.state request.targetPubkey).map (·.val) = some source.toNat)
    {after : BeaconState preset last.fork}
    (ok : processConsolidationRequest config last.state electra request = .ok after) :
    after = last.state :=
  run.processConsolidationRequest_unchanged_of_target_exited (Nat.le_refl _)
    (upgradeToPq_exitingAt_of_moved upgraded selected unregistered) resolved ok

/-- **After the upgrade, an exit request that resolves to a moved source is a no-op.** -/
theorem Run.processVoluntaryExitRequest_unchanged_of_moved
    (run : Run config checks ⟨.pq, post⟩ last) (upgraded : upgradeToPq config pre = .ok post)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    (unregistered : MassConsolidation.Ranked.registeredAt pre source.toNat = false)
    {late : .pq ≤ last.fork} {request : VoluntaryExitRequest}
    (resolved : (findValidatorByPubkey last.state (requestPubkey request.pubkey)).map (·.val) =
      some source.toNat)
    {after : BeaconState preset last.fork}
    (ok : processVoluntaryExitRequest config last.state late request = .ok after) :
    after = last.state :=
  run.processVoluntaryExitRequest_unchanged_of_exited (Nat.le_refl _)
    (upgradeToPq_exitingAt_of_moved upgraded selected unregistered) resolved ok

/-- **After the upgrade, a withdrawal request that the pin resolves to a moved source is a no-op.**

A legacy key changes nothing by the guard. -/
theorem Run.processWithdrawalRequest_unchanged_of_xmss_moved
    (run : Run config checks ⟨.pq, post⟩ last) (upgraded : upgradeToPq config pre = .ok post)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    (unregistered : MassConsolidation.Ranked.registeredAt pre source.toNat = false)
    {electra : .pectra ≤ last.fork} {request : WithdrawalRequest}
    (resolved : (findValidatorByXmssPubkey last.state
      (requestXmssPubkey request.validatorPubkey.bytes)).map (·.val) = some source.toNat)
    {after : BeaconState preset last.fork}
    (ok : processWithdrawalRequest config last.state electra request = .ok after) :
    after = last.state :=
  have ⟨late, keys⟩ := run.keysAt_of_upgradeToPq upgraded
  processWithdrawalRequest_unchanged_of_xmss_exiting late keys resolved
    (run.exitingAt_of_pq (Nat.le_refl _)
      (upgradeToPq_exitingAt_of_moved upgraded selected unregistered)) ok

/-- **After the upgrade, a consolidation request from a moved source, by the pin, is a no-op.**

A legacy key changes nothing by the guard. -/
theorem Run.processConsolidationRequest_unchanged_of_xmss_source_moved
    (run : Run config checks ⟨.pq, post⟩ last) (upgraded : upgradeToPq config pre = .ok post)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    (unregistered : MassConsolidation.Ranked.registeredAt pre source.toNat = false)
    {electra : .pectra ≤ last.fork} {request : ConsolidationRequest}
    (resolved : (findValidatorByXmssPubkey last.state
      (requestXmssPubkey request.sourcePubkey.bytes)).map (·.val) = some source.toNat)
    {after : BeaconState preset last.fork}
    (ok : processConsolidationRequest config last.state electra request = .ok after) :
    after = last.state :=
  have ⟨late, keys⟩ := run.keysAt_of_upgradeToPq upgraded
  processConsolidationRequest_unchanged_of_xmss_source_exiting late keys resolved
    (run.exitingAt_of_pq (Nat.le_refl _)
      (upgradeToPq_exitingAt_of_moved upgraded selected unregistered)) ok

/-- **After the upgrade, a consolidation request into a moved source, by the pin, is a no-op.**

A legacy key changes nothing by the guard. -/
theorem Run.processConsolidationRequest_unchanged_of_xmss_target_moved
    (run : Run config checks ⟨.pq, post⟩ last) (upgraded : upgradeToPq config pre = .ok post)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    (unregistered : MassConsolidation.Ranked.registeredAt pre source.toNat = false)
    {electra : .pectra ≤ last.fork} {request : ConsolidationRequest}
    (resolved : (findValidatorByXmssPubkey last.state
      (requestXmssPubkey request.targetPubkey.bytes)).map (·.val) = some source.toNat)
    {after : BeaconState preset last.fork}
    (ok : processConsolidationRequest config last.state electra request = .ok after) :
    after = last.state :=
  have ⟨late, keys⟩ := run.keysAt_of_upgradeToPq upgraded
  processConsolidationRequest_unchanged_of_xmss_target_exiting late keys resolved
    (run.exitingAt_of_pq (Nat.le_refl _)
      (upgradeToPq_exitingAt_of_moved upgraded selected unregistered)) ok

/-- **After the upgrade, an exit request that the pin resolves to a moved source is a no-op.** -/
theorem Run.processVoluntaryExitRequest_unchanged_of_xmss_moved
    (run : Run config checks ⟨.pq, post⟩ last) (upgraded : upgradeToPq config pre = .ok post)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    (unregistered : MassConsolidation.Ranked.registeredAt pre source.toNat = false)
    {late : .pq ≤ last.fork} {request : VoluntaryExitRequest}
    (resolved :
      (findValidatorByXmssPubkey last.state request.pubkey).map (·.val) = some source.toNat)
    {after : BeaconState preset last.fork}
    (ok : processVoluntaryExitRequest config last.state late request = .ok after) :
    after = last.state :=
  processVoluntaryExitRequest_unchanged_of_xmss_exiting (run.keysAt_of_upgradeToPq upgraded).2
    resolved
    (run.exitingAt_of_pq (Nat.le_refl _)
      (upgradeToPq_exitingAt_of_moved upgraded selected unregistered)) ok

end EthLib.Consensus
