module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Transition.BuilderRequests

/-!
# `Consensus.Transition.ExecutionAddress`

From Izar a validator holds an execution address in place of withdrawal credentials.

The upgrade takes the address that `0x01` or `0x02` credentials name.

It gives every other validator the zero address (izar/fork.md).

`upgradeExecutionAddress` in `Transition.IzarValidators` defines that conversion.

A deposit for a new validator takes the last 20 bytes of its credentials (izar/beacon-chain.md).
Before that, a new key with `0x00` credentials changes nothing.

Withdrawals pay the execution address, and only a nonzero one.

A withdrawal or consolidation request must name the validator's execution address as its source.

So the balance of a validator with the zero address stays frozen.

This needs that no request has the zero address as its source.

The specification does not exclude one.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- Izar `get_validator_from_deposit` (izar/beacon-chain.md): the last 20 bytes of the credentials.

It reads them whatever their prefix. `apply_pending_deposit` drops a new `0x00` validator first. -/
def depositExecutionAddress (credentials : Bytes32) : ExecutionAddress :=
  credentialAddress credentials

/-- From Izar: whether a validator has a nonzero execution address (beacon-chain.md:1690, :1724). -/
def hasExecutionAddress (validator : Validator) : Bool :=
  validator.executionAddress != Validator.zeroAddress

/-- The address that the withdrawals of a validator pay at a fork.

From Izar it is the execution address, and before it the last 20 bytes of the credentials. -/
def withdrawalAddress (fork : Base.Fork) (validator : Validator) : ExecutionAddress :=
  if .izar ≤ fork then validator.executionAddress
  else credentialAddress validator.withdrawalCredentials

/-- Whether an execution-layer request from `source` may act for a validator at a fork.

From Izar the source must be its execution address (beacon-chain.md:4041, :4205, :4360).

Before it, from Electra, its credentials must have the prefix `0x01` or `0x02` and name the source. -/
def isAuthorizedRequestSource (fork : Base.Fork) (validator : Validator)
    (source : ExecutionAddress) : Bool :=
  if .izar ≤ fork then validator.executionAddress == source
  else hasExecutionWithdrawalCredential validator &&
    credentialAddress validator.withdrawalCredentials == source

end EthLib.Consensus
