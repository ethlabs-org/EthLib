module

public import EthLib.Consensus.Transition.PqRegistrations

/-!
# PQ signing keys and signatures

The [PQ beacon chain] reads keys from Heze's registration lists, without changing BLS identifiers.

[PQ beacon chain]: https://github.com/ethlabs-org/consensus-specs/blob/b533f09bca0f37ddb4964ae17c583bbc68fb9c42/specs/_features/pq/beacon-chain.md#new-get_validator_xmss_pubkey
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- PQ `get_validator_xmss_pubkey`: the first half of the first matching registration, else zero. -/
def getValidatorXmssPubkey (state : BeaconState preset fork) (heze : .hegota ≤ fork)
    (index : ValidatorIndex) : XMSSPubkey :=
  match (state.validatorPqRegistrations heze).data.find? (·.validatorIndex == index) with
  | some registration => pqKey registration.pqData
  | none => Vector.replicate 36 0

/-- PQ `get_validator_vrf_root`: the second half of the same registration, else zero. -/
def getValidatorVrfRoot (state : BeaconState preset fork) (heze : .hegota ≤ fork)
    (index : ValidatorIndex) : VRFRoot :=
  match (state.validatorPqRegistrations heze).data.find? (·.validatorIndex == index) with
  | some registration => Vector.ofFn fun i => registration.pqData[36 + i.val]
  | none => Vector.replicate 36 0

/-- PQ `get_builder_xmss_pubkey`: look up the registration under the builder's retained BLS key. -/
def getBuilderXmssPubkey (state : BeaconState preset fork) (heze : .hegota ≤ fork)
    (index : BuilderIndex) : Except AccessorError XMSSPubkey := do
  let builder ← getBuilder state (Nat.le_trans (by decide) heze) index
  match (state.builderPqRegistrations heze).data.find? (·.builderPubkey == builder.pubkey) with
  | some registration => return registration.pqData
  | none => return Vector.replicate 36 0

end EthLib.Consensus
