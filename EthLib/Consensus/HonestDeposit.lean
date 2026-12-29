module

public import EthLib.Consensus.Containers.Requests
public import EthLib.Consensus.HonestVrf

/-!
# `Consensus.HonestDeposit`

The deposit that a new validator submits after the Izar upgrade.

A deposit then carries no signature, and its signature field holds the VRF root.

The section "Submit deposit" of the Izar `validator.md` gives its bytes.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

/-- The signature field of a deposit after the upgrade: the VRF root, then 56 zero bytes.

So says Izar `validator.md`, "Submit deposit". -/
def honestDepositSignature (vrfRoot : VRFRoot) : BLSSignature :=
  vrfRoot ++ Vector.replicate 56 (0 : UInt8)

/-- The deposit request that a new validator submits after the upgrade.

It names the validator's XMSS key and carries the root of the tree of its VRF seed.

```text
    pubkey:    [ 8 zero bytes | XMSS public key: 40 ]
    signature: [ VRF root: 40 | 56 zero bytes ]
```

The validator chooses the credentials, and the deposit contract gives the index.

Bytes 12 to 31 of the credentials are its execution address.

Bytes 1 and 2 can set its sweep threshold in ETH, little-endian. -/
def honestDepositRequest (key : XMSSPubkey) (vrfSeed withdrawalCredentials : Bytes32)
    (amount : Gwei) (index : UInt64) : DepositRequest where
  pubkey := requestPubkey key
  withdrawalCredentials := withdrawalCredentials
  amount := amount
  signature := honestDepositSignature (computeVrfRoot vrfSeed)
  index := index

end EthLib.Consensus
