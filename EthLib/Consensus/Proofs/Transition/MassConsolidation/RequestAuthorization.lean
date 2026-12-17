module

public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Transition.PqRegistrations

/-!
# Execution-layer requests act only for credentials that name their sender

From Electra, a withdrawal request and the source of a consolidation request need credentials
with the prefix `0x01` or `0x02` whose address sent the request (electra/beacon-chain.md:1691–1800
at d6491af02).

A switch to compounding needs `0x01` credentials from the address that sent it.

From Heze, a PQ registration, which carries a sweep threshold, needs the same of its source.

So a request that names a validator with `0x00` credentials changes nothing.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The `0x01` prefix names an address. -/
theorem hasExecutionWithdrawalCredential_of_eth1 {v : Validator}
    (eth1 : hasEth1WithdrawalCredential v = true) : hasExecutionWithdrawalCredential v = true := by
  simp [hasExecutionWithdrawalCredential, eth1]

/-- The first validator with a key is the one at the position that the key's lookup returns. -/
private theorem first_validator {s : BeaconState preset fork} {key : Cryptography.Bls.BLSPubkey}
    {position : Fin s.validators.data.size} (first : findValidatorByPubkey s key = some position)
    {index : ValidatorIndex} {v : Validator}
    (named : (findValidatorByPubkey s key).map (·.val) = some index.toNat)
    (found : s.validators.data[index.toNat]? = some v) : v = s.validators.data[position] := by
  rw [first, Option.map_some, Option.some.injEq] at named
  rw [← named, Array.getElem?_eq_getElem position.isLt, Option.some.injEq] at found
  exact found.symm

/-- From Electra, a withdrawal request that changes the state comes from the address of its
validator's credentials, which have the prefix `0x01` or `0x02`.

The validator is the first with the key of the request. -/
theorem processWithdrawalRequest_authorized {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) (changed : t ≠ s) :
    ∃ position, findValidatorByPubkey s request.validatorPubkey = some position ∧
      hasExecutionWithdrawalCredential s.validators.data[position] = true ∧
      credentialAddress s.validators.data[position].withdrawalCredentials =
        request.sourceAddress := by
  rcases withdrawalRequest_cases ok with same | ⟨index, v, accepted, -⟩ |
      ⟨index, v, -, accepted, -⟩
  · exact absurd same changed
  all_goals
    obtain ⟨position, first, -⟩ := Option.map_eq_some_iff.mp accepted.first
    obtain rfl := first_validator first accepted.first accepted.found
    exact ⟨position, first, accepted.execution, accepted.address⟩

/-- From Electra, a withdrawal request for a validator with `0x00` credentials changes nothing. -/
theorem processWithdrawalRequest_frozen {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t)
    {position : Fin s.validators.data.size}
    (first : findValidatorByPubkey s request.validatorPubkey = some position)
    (frozen : hasExecutionWithdrawalCredential s.validators.data[position] = false) : t = s := by
  by_cases changed : t = s
  · exact changed
  exfalso
  obtain ⟨position', first', execution, -⟩ := processWithdrawalRequest_authorized ok changed
  rw [first, Option.some.injEq] at first'
  subst first'
  rw [frozen] at execution
  cases execution

/-- From Electra, a consolidation request that changes the state comes from the address of its
source's credentials, which have the prefix `0x01` or `0x02`.

This covers both a switch to compounding and a queued consolidation.

The source is the first validator with the source key of the request. -/
theorem processConsolidationRequest_authorized {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) (changed : t ≠ s) :
    ∃ position, findValidatorByPubkey s request.sourcePubkey = some position ∧
      hasExecutionWithdrawalCredential s.validators.data[position] = true ∧
      credentialAddress s.validators.data[position].withdrawalCredentials =
        request.sourceAddress := by
  rcases consolidationRequest_cases ok with same | ⟨index, v, switch, -⟩ |
      ⟨sourceIndex, source, targetIndex, target, accepted, -⟩
  · exact absurd same changed
  · obtain ⟨position, first, -⟩ := Option.map_eq_some_iff.mp switch.first
    obtain rfl := first_validator first switch.first switch.found
    have valid := switch.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true, beq_iff_eq] at valid
    exact ⟨position, first, hasExecutionWithdrawalCredential_of_eth1 valid.1.1.2,
      valid.1.1.1.2⟩
  · obtain ⟨position, first, -⟩ := Option.map_eq_some_iff.mp accepted.sourceFirst
    obtain rfl := first_validator first accepted.sourceFirst accepted.sourceAt
    exact ⟨position, first, accepted.execution, accepted.address⟩

/-- From Electra, a consolidation request whose source has `0x00` credentials changes nothing. -/
theorem processConsolidationRequest_frozen {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t)
    {position : Fin s.validators.data.size}
    (first : findValidatorByPubkey s request.sourcePubkey = some position)
    (frozen : hasExecutionWithdrawalCredential s.validators.data[position] = false) : t = s := by
  by_cases changed : t = s
  · exact changed
  exfalso
  obtain ⟨position', first', execution, -⟩ := processConsolidationRequest_authorized ok changed
  rw [first, Option.some.injEq] at first'
  subst first'
  rw [frozen] at execution
  cases execution

/-- From Heze, a PQ registration whose source has `0x00` credentials changes nothing.

Such a registration is the only request of the model that carries a sweep threshold. -/
theorem processValidatorPqRegistrationRequest_frozen {s t : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {request : ValidatorPQRegistrationRequest}
    (ok : processValidatorPqRegistrationRequest s heze request = .ok t)
    {position : Fin s.validators.data.size}
    (first : findValidatorByPubkey s request.sourcePubkey = some position)
    (frozen : hasExecutionWithdrawalCredential s.validators.data[position] = false) : t = s := by
  unfold processValidatorPqRegistrationRequest at ok
  simp only [first, bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok; done)
    | simp_all

end EthLib.Consensus.MassConsolidation.Ranked
