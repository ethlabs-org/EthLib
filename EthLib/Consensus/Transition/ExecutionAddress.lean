module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Transition.BuilderRequests

/-!
# `Consensus.Transition.ExecutionAddress`

From Izar a validator holds an execution address in place of withdrawal credentials.

The upgrade takes the address that `0x01` or `0x02` credentials name, and gives every other
validator the zero address (izar/fork.md:95–100 at ethlabs-org/consensus-specs 1880af939).
`upgradeExecutionAddress` in `Transition.IzarValidators` (e003496d) defines that conversion.

A deposit for a new validator takes the last 20 bytes of its credentials (beacon-chain.md:3669).
Before that, a new key with `0x00` credentials changes nothing (:2518).

Withdrawals pay the execution address, and only a nonzero one (:1685–1730).

A request acts for a validator when its source is the validator's execution address
(:4041, :4205, :4360).

So the balance of a validator with the zero address stays frozen, provided that no request
has the zero address as its source; the specification does not exclude one.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- Izar `get_validator_from_deposit` (beacon-chain.md:3669): the last 20 bytes of the credentials.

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
