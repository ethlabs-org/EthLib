module

public import EthLib.Consensus.Containers.Misc

/-!
# `Consensus.Credentials`

The kinds of withdrawal credentials of a validator, and what each kind allows.

The first byte of the credentials is a prefix that names their kind.

From Capella, credentials with the execution address prefix let the balance go to that address.

From Electra, compounding credentials also name an address, as [EIP-7251] specifies.

Their effective balance may grow past the activation balance.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- From Capella: whether a validator has credentials that name an execution address.

The first byte of its credentials is the execution address prefix. -/
def hasEth1WithdrawalCredential (validator : Validator) : Bool :=
  -- Byte 0 of the credentials is `0x01`.
  validator.withdrawalCredentials[0] == ETH1_ADDRESS_WITHDRAWAL_PREFIX[0]

/-- From Electra: whether withdrawal credentials are compounding.

Their first byte is the compounding prefix. -/
def isCompoundingWithdrawalCredential (credentials : Bytes32) : Bool :=
  -- Byte 0 of the credentials is `0x02`.
  credentials[0] == COMPOUNDING_WITHDRAWAL_PREFIX[0]

/-- From Electra: whether a validator has compounding credentials. -/
def hasCompoundingWithdrawalCredential (validator : Validator) : Bool :=
  isCompoundingWithdrawalCredential validator.withdrawalCredentials

/-- From Electra: whether a validator has credentials that name an execution address.

Both the execution address prefix and the compounding prefix name one. -/
def hasExecutionWithdrawalCredential (validator : Validator) : Bool :=
  -- Byte 0 of the credentials is `0x01` or `0x02`.
  hasEth1WithdrawalCredential validator || hasCompoundingWithdrawalCredential validator

/-- From Electra: the largest effective balance of a validator.

[EIP-7251] raises it for compounding credentials, and keeps the activation balance otherwise.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/
def getMaxEffectiveBalance (preset : Preset) (validator : Validator) : Gwei :=
  -- `MAX_EFFECTIVE_BALANCE_ELECTRA` with compounding credentials, else `MIN_ACTIVATION_BALANCE`.
  if hasCompoundingWithdrawalCredential validator then preset.MAX_EFFECTIVE_BALANCE_ELECTRA
  else preset.MIN_ACTIVATION_BALANCE

/-- PQ `bytes_to_uint16`: the integer of two bytes, little-endian. -/
def bytesToUint16 (low high : UInt8) : UInt16 :=
  low.toUInt16 + 256 * high.toUInt16

/-- The largest effective balance of a validator at a fork.

Before Electra it is the same for every validator.

From PQ it is `get_max_effective_balance` at spec [30c8fc45e].

Bytes 1 and 2 of compounding credentials then hold it in ETH, little-endian.

Only values in `[MAX_EFFECTIVE_BALANCE_ELECTRA, MAX_EFFECTIVE_BALANCE_PQ]` count.

Any other value reads as `MAX_EFFECTIVE_BALANCE_ELECTRA`, so a stored value can only raise the cap.

[30c8fc45e]: https://github.com/ethlabs-org/consensus-specs/blob/30c8fc45edc4c9e07ed3471fb9f2935dfa9fb8e8/specs/_features/pq/beacon-chain.md#modified-get_max_effective_balance -/
def withdrawalMaxEffectiveBalance (preset : Preset) (fork : Base.Fork) (validator : Validator) :
    Gwei :=
  if .pq ≤ fork && hasCompoundingWithdrawalCredential validator then
    -- The stored maximum, `increments * EFFECTIVE_BALANCE_INCREMENT`.
    --
    -- The spec multiplies in `Gwei`; a value in the range fits 64 bits, so the product is exact.
    let credentials := validator.withdrawalCredentials
    let increments := bytesToUint16 credentials[1] credentials[2]
    let stored := increments.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    if preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ stored ∧
        stored ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat then stored.toUInt64
    else preset.MAX_EFFECTIVE_BALANCE_ELECTRA
  -- From Electra by the credentials, and before it `MAX_EFFECTIVE_BALANCE` for every validator.
  else if .pectra ≤ fork then getMaxEffectiveBalance preset validator
  else preset.MAX_EFFECTIVE_BALANCE

/-- PQ `set_max_effective_balance`, at spec [b002504af] (commit 8a8cf639f).

It stores a maximum effective balance in bytes 1 and 2 of the credentials, in ETH, little-endian.

It is not the spec function on a generic preset: it truncates the count to 16 bits, where the
spec fails. Its callers check the count first (`switchToCompoundingValidator`,
`mergeConsolidationRegistrations`), and the proofs read it in this form.

The spec calls it only with `MAX_EFFECTIVE_BALANCE_PQ`, whose count of ETH fits 16 bits.

[b002504af]: https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#new-set_max_effective_balance -/
def setMaxEffectiveBalance (preset : Preset) (validator : Validator) (maxEffectiveBalance : Gwei) :
    Validator :=
  let increments := (maxEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toUInt16
  { validator with
    withdrawalCredentials := (validator.withdrawalCredentials.set 1 increments.toUInt8).set 2
      (increments >>> 8).toUInt8 }

end EthLib.Consensus
