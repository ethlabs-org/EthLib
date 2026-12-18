import PqRing.BoundaryControl
import PqRing.RegisteredExecutionControl

/-!
# Control: the upgrade to PQ merges no registration, and Heze ignores a request with no target

Control for pq-orbit dcf80de99, which removes the mass consolidation (pq-orbit-swarm task 391).

Before that commit, PQ data that opened with 24 zero bytes named a validator to consolidate into.

The upgrade moved such a source's balance into its target and exited the source.

Heze accepted such data only when the named validator held a registration.

Both theorems fail on the library before the port.

- `prefix_kept`: on BoundaryControl's `heze`, validator 1 registers 32 zero bytes, then 0's key.
  Validator 0 is compounding, with the same address, and registered: the old merge took it.
  After any successful upgrades to Izar and then PQ, validator 1 keeps its balance of 2048 ETH.
  It also has no exit.
  `prefix_kept_exists`: such upgrades exist.
- `prefix_request_ignored`: on RegisteredExecutionControl's `heze`, nothing is appended.
  From spec af30c331f the request is a consolidation, and it names no validator.
  Its data is 32 zero bytes, then a key that no validator holds.
  The old handler refused it, since that key named no registered validator.

The states are constructed, not runs from genesis.
-/

namespace EthLib.Consensus.NoMergeControl

open Base Uint64 Serialization.Ssz

/-- After successful upgrades from BoundaryControl's `heze`, validator 1 keeps balance and exit.

The upgrade to Izar runs `compute_validators`, and the upgrade to PQ keeps the registry. -/
theorem prefix_kept {mid : BeaconState Preset.minimal .izar} {post : BeaconState Preset.minimal .pq}
    (izar : upgradeToIzar BoundaryControl.config BoundaryControl.heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok post) :
    post.balances.data[1]? = some 2048000000000 ∧
      (post.validators.data[1]?).map (·.exitEpoch) = some FAR_FUTURE_EPOCH := by
  have balances := upgradeToIzar_balances izar rfl
  have computed := upgradeToIzar_validators izar rfl
  obtain ⟨validatorsKept, balancesKept, -⟩ := upgradeToPq_carry ok
  have facts := of_decide_eq_true BoundaryControl.mergedFacts_heze
  obtain ⟨validators, registered, -, -⟩ := facts
  have found : (removeUnfinalizedPqRegistrations BoundaryControl.heze).validators.data[1]? =
      some (BoundaryControl.member 2) := by
    rw [validators]
    rfl
  have kept := computeValidators_registered computed found (registered 1 (by decide))
  refine ⟨?_, ?_⟩
  · rw [balancesKept, balances]
    rfl
  · rw [validatorsKept, kept]
    simp only [Option.map_some, upgradePqKeys_exitEpoch, computeRegisteredValidator]
    rfl

/-- Such upgrades exist, so `prefix_kept` is not vacuous. -/
theorem prefix_kept_exists :
    ∃ mid post, upgradeToIzar BoundaryControl.config BoundaryControl.heze = .ok mid ∧
      upgradeToPq BoundaryControl.config mid = .ok post ∧
      post.balances.data[1]? = some 2048000000000 ∧
      (post.validators.data[1]?).map (·.exitEpoch) = some FAR_FUTURE_EPOCH := by
  obtain ⟨mid, post, izar, ok⟩ := BoundaryControl.upgrades_heze_ok
  exact ⟨mid, post, izar, ok, prefix_kept izar ok⟩

/-- A request from RegisteredExecutionControl's validator, with prefix data naming no validator. -/
def prefixRequest : ValidatorPQRegistrationRequest :=
  ⟨RegisteredExecutionControl.address, ⟨Vector.replicate 48 9⟩,
    Vector.ofFn fun i : Fin 80 => if i.val < 32 then 0 else 77, 0⟩

/-- Heze ignores the request: from spec af30c331f its 32 zero bytes make it a consolidation.

Its last 48 bytes name no validator, so it has no target (pq-orbit-swarm task 526). -/
theorem prefix_request_ignored :
    (match processValidatorPqRegistrationRequest RegisteredExecutionControl.heze
        ⟨Nat.le_refl _, by decide⟩ prefixRequest with
      | .ok after => (after.validatorPqRegistrations (by decide)).data.size
      | .error _ => 1) = 0 := by
  decide +kernel

#print axioms prefix_kept
#print axioms prefix_kept_exists
#print axioms prefix_request_ignored

end EthLib.Consensus.NoMergeControl
