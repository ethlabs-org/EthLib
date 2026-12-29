module

public import EthLib.Consensus.Transition.Block

/-!
# Proofs: when a signature in a block verifies

Before Izar the signatures in a block are BLS signatures, and from Izar leanXMSS signatures.

The message of each is the signing root of an object, in a domain of the state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- The signing root of an object passes a check, in a domain of a state.

The domain is that of a kind of message in an epoch, by default the epoch of the state. -/
def Signed {α : Type} [SszType α] (config : Config) (state : BeaconState preset fork)
    (kind : DomainType) (epoch : Option Epoch) (message : α) (verifies : Root → Bool) : Prop :=
  ∃ domain root, getDomain config state kind epoch = .ok domain ∧
    computeSigningRoot message domain = .ok root ∧ verifies root = true

/-- A leanXMSS signature of an object verifies under a key. -/
abbrev XmssSigned {α : Type} [SszType α] (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (key : XMSSPubkey) (kind : DomainType)
    (epoch : Option Epoch) (message : α) (signature : XMSSSignature) : Prop :=
  Signed config state kind epoch message fun root =>
    checks.xmssVerify key (pqSigningMessage root) signature

/-- A BLS signature of an object verifies under a key. -/
abbrev BlsSigned {α : Type} [SszType α] (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (key : BLSPubkey) (kind : DomainType)
    (epoch : Option Epoch) (message : α) (signature : BLSSignature) : Prop :=
  Signed config state kind epoch message fun root =>
    checks.verify key (bytesOfVector root) signature

/-- A BLS signature of an object verifies under several keys together. -/
abbrev BlsAggregateSigned {α : Type} [SszType α] (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (keys : Array BLSPubkey) (kind : DomainType)
    (epoch : Option Epoch) (message : α) (signature : BLSSignature) : Prop :=
  Signed config state kind epoch message fun root =>
    checks.fastAggregateVerify keys (bytesOfVector root) signature

/-- A signature stays valid on a state with the same fork versions, genesis root and slot. -/
theorem Signed.of_kept {α : Type} [SszType α] {config : Config}
    {state after : BeaconState preset fork} {kind : DomainType} {epoch : Option Epoch}
    {message : α} {verifies : Root → Bool}
    (signed : Signed config state kind epoch message verifies)
    (slot : after.slot = state.slot) (versions : after.forkVersions = state.forkVersions)
    (genesis : after.genesisValidatorsRoot = state.genesisValidatorsRoot) :
    Signed config after kind epoch message verifies := by
  obtain ⟨domain, root, domainOk, rest⟩ := signed
  refine ⟨domain, root, ?_, rest⟩
  rw [← domainOk]
  simp only [getDomain, getCurrentEpoch, slot, versions, genesis]

end EthLib.Consensus
