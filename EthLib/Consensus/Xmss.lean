module

public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Cryptography.Xmss.SingleTreeSign

/-!
# PQ signing keys

From PQ each validator and builder record holds its XMSS public key.

Each validator record also holds its VRF root.

The ring's PQ beacon chain reads them in every signature and VRF check.

A validator or builder signs with `xmss_sign`, from the 32-byte seed of its key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- `state.validators[index].pubkey` from PQ: the XMSS key of the validator record.

An index outside the registry, where the spec fails, gives the zero key. -/
def getValidatorXmssPubkey (state : BeaconState preset fork) (_heze : .hegota ≤ fork)
    (index : ValidatorIndex) : XMSSPubkey :=
  match state.validators.data[index.toNat]? with
  | some validator => validator.xmssPubkey
  | none => Validator.zeroKey

/-- `state.validators[index].vrf_root` from PQ: the VRF root of the validator record.

An index outside the registry, where the spec fails, gives the zero root. -/
def getValidatorVrfRoot (state : BeaconState preset fork) (_heze : .hegota ≤ fork)
    (index : ValidatorIndex) : VRFRoot :=
  match state.validators.data[index.toNat]? with
  | some validator => validator.vrfRoot
  | none => Validator.zeroKey

/-- `state.builders[index].pubkey` from PQ: the XMSS key of the builder record. -/
def getBuilderXmssPubkey (state : BeaconState preset fork) (heze : .hegota ≤ fork)
    (index : BuilderIndex) : Except AccessorError XMSSPubkey := do
  let builder ← getBuilder state (Nat.le_trans (by decide) heze) index
  return builder.xmssPubkey

/-- Why `xmss_sign` gives no signature. -/
inductive XmssSignError where
  /-- The key has no leaf at the index: it is at least `2^32`, or outside the key's leaves. -/
  | leafOutsideKey (leafIndex : UInt64)
  /-- No randomizer trial of the signer gives a codeword, which has negligible probability. -/
  | noCodeword (leafIndex : UInt64)
  deriving DecidableEq, Repr

/-- PQ `xmss_sign`, the leanXMSS signature of 36 bytes at a leaf of the key of a seed.

It is `xmss.Sign(privkey, leaf_index, message)` (beacon-chain.md:996–1010 at `196f71028`).

The specification's key covers every leaf, `KeyLeaves.all`.

The consensus test keys are pruned to the leaves from 32,256 to 33,279, so their public keys differ.

The library refuses an index at or above `2^32`, which no key holds, and does not wrap it. -/
def xmssSign (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32)
    (leafIndex : UInt64) (message : Vector UInt8 36) : Except XmssSignError XMSSSignature :=
  -- The library takes a 32-bit leaf index, and the key must hold the leaf.
  if leafIndex.toNat < 2 ^ 32 ∧ leaves.contains leafIndex.toNat then
    match Cryptography.Xmss.SingleTree.sign privkey leaves (UInt32.ofNat leafIndex.toNat)
        message with
    | some signature =>
      return (Cryptography.Xmss.SingleTree.signatureBytes signature).cast (by decide)
    | none => throw (.noCodeword leafIndex)
  else throw (.leafOutsideKey leafIndex)

end EthLib.Consensus
