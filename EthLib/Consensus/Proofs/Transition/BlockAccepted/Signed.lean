module

public import EthLib.Consensus.Transition.Block

/-!
# Proofs: when a leanXMSS signature in a block verifies

From Izar every signature in a block is a leanXMSS signature.

Its message is the signing root of an object, in a domain of the state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset}

/-- A leanXMSS signature of an object verifies under a key, in a domain of an Izar state.

The domain is that of a kind of message in an epoch, by default the epoch of the state. -/
def XmssSigned {α : Type} [SszType α] (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (key : XMSSPubkey) (kind : DomainType)
    (epoch : Option Epoch) (message : α) (signature : XMSSSignature) : Prop :=
  ∃ domain root, getDomain config state kind epoch = .ok domain ∧
    computeSigningRoot message domain = .ok root ∧
    checks.xmssVerify key (pqSigningMessage root) signature = true

/-- A signature stays valid on a state with the same fork versions, genesis root and slot. -/
theorem XmssSigned.of_kept {α : Type} [SszType α] {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset .pq} {key : XMSSPubkey} {kind : DomainType}
    {epoch : Option Epoch} {message : α} {signature : XMSSSignature}
    (signed : XmssSigned config checks state key kind epoch message signature)
    (slot : after.slot = state.slot) (versions : after.forkVersions = state.forkVersions)
    (genesis : after.genesisValidatorsRoot = state.genesisValidatorsRoot) :
    XmssSigned config checks after key kind epoch message signature := by
  obtain ⟨domain, root, domainOk, rest⟩ := signed
  refine ⟨domain, root, ?_, rest⟩
  rw [← domainOk]
  simp only [getDomain, getCurrentEpoch, slot, versions, genesis]

end EthLib.Consensus
