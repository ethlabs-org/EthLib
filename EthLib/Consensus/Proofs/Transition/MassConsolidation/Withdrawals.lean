module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Caps
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Credentials
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Exit
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Sweep

/-!
# Withdrawals of a moved source after the PQ upgrade

See electra/beacon-chain.md:699–730 and :1379–1478 at d6491af02, and `Sweep` for the PQ changes.

An applied source without a surviving key exits by the fork, so no queued partial pays it.

The upgrade keeps the address that each validator's credentials name.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-! ## Queued partial withdrawals -/

/-- A validator with a set exit epoch is not eligible for a queued partial withdrawal. -/
private theorem isEligibleForPartialWithdrawals_eq_false_of_exiting {v : Validator}
    (exiting : v.exitEpoch ≠ FAR_FUTURE_EPOCH) (balance : Gwei) :
    isEligibleForPartialWithdrawals preset fork v balance = false := by
  simp [isEligibleForPartialWithdrawals, exiting]

/-- From Electra, no queued partial withdrawal of a payload names an exiting validator.

`ok` assumes that the call succeeds. -/
theorem getPendingPartialWithdrawals_ne_of_exiting {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {start : WithdrawalIndex} {prior partials : Array Withdrawal}
    {next : WithdrawalIndex} {processed : Nat}
    (ok : getPendingPartialWithdrawals state electra start prior = .ok (partials, next, processed))
    {index : ValidatorIndex} {v : Validator} (found : getValidator state index = .ok v)
    (exiting : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ k (inside : k < partials.size), partials[k].validatorIndex ≠ index := by
  intro k inside same
  obtain ⟨pending, -, validator, left, -, named, read, -, eligible, -⟩ :=
    getPendingPartialWithdrawals_pays ok k inside
  rw [← named, same, found, Except.ok.injEq] at read
  subst read
  rw [isEligibleForPartialWithdrawals_eq_false_of_exiting exiting] at eligible
  cases eligible

/-- An applied source without a surviving key cannot receive a queued partial withdrawal. -/
theorem upgradeToPq_ineligible_of_applied {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {t : ValidatorIndex × ValidatorIndex × Gwei}
    (applied : t ∈ appliedTransfers (removeUnfinalizedRegistrations pre))
    (unregistered : registeredAt pre t.1.toNat = false) :
    ∃ w, post.validators.data[t.1.toNat]? = some w ∧
      ∀ balance, isEligibleForPartialWithdrawals preset .pq w balance = false := by
  obtain ⟨w, found, -, exiting⟩ := upgradeToPq_exit_of_applied ok applied unregistered
  exact ⟨w, found, isEligibleForPartialWithdrawals_eq_false_of_exiting exiting⟩

/-! ## The address through the upgrade -/

/-- `compute_validators` on one validator keeps its credentials. -/
theorem upgradePqValidator_credentials {epoch delay : Epoch} {registered : Bool}
    {v w : Validator} (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w.withdrawalCredentials = v.withdrawalCredentials := by
  rw [upgradePqValidator_eq ok]
  split <;> rfl

/-- A successful upgrade keeps the address that each validator's credentials name.

It keeps all 32 bytes of the credentials, and the address is bytes 12 to 31. -/
theorem upgradeToPq_credentialAddress {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    (inRange : i < pre.validators.data.size) :
    ∃ w, post.validators.data[i]? = some w ∧
      credentialAddress w.withdrawalCredentials =
        credentialAddress pre.validators.data[i].withdrawalCredentials := by
  obtain ⟨w, found, same⟩ := upgradeToPq_withdrawalCredentials ok inRange
  exact ⟨w, found, by rw [same]⟩

end EthLib.Consensus.MassConsolidation.Ranked
