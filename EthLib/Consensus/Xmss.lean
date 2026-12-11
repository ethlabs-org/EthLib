module

public import EthLib.Consensus.Transition.PqRegistrations

/-!
# PQ signing keys

From PQ each validator and builder record holds its XMSS public key.

Each validator record also holds its VRF root.

The [PQ beacon chain] reads them in every signature and VRF check.

[PQ beacon chain]: https://github.com/ethlabs-org/consensus-specs/blob/1747ff569be33c94f41d36284506caa94d1d72b6/specs/_features/pq/beacon-chain.md#modified-is_valid_indexed_attestation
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

end EthLib.Consensus
