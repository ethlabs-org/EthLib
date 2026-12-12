module

public import EthLib.Base.Fork
public import EthLib.Consensus.Containers.Misc
public import EthLib.Serialization.Ssz.Typed.Choice
public import EthLib.Serialization.Ssz.Typed.ForkKind
public import EthLib.Serialization.Ssz.Typed.Since

/-!
# `Consensus.Containers.Attestation`

Attestations, their indexed form, attester slashings and aggregates, at every fork.

Before Electra an attestation covers one committee.

From Electra one attestation covers several committees of a slot, as [EIP-7549] specifies.

Its bits then run over all those committees, and a bit vector says which committees take part.

From Gloas the bits and the indices have no limit in their type.

An attestation and its indexed form are then progressive containers, as [EIP-7688] specifies.

The other containers here only hold those two, so their own kind does not change.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
[EIP-7688]: https://eips.ethereum.org/EIPS/eip-7688#converted-types
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

/-- The largest number of validators that one attestation covers at a fork.

Before Electra it is the largest size of a committee.

From Electra it is that size times the largest number of committees in a slot. -/
def maxAttesters (preset : Preset) (fork : Fork) : Nat :=
  if .pectra ≤ fork then
    preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat
  else preset.MAX_VALIDATORS_PER_COMMITTEE.toNat

/-- PQ `XMSSPubkey`: a leanXMSS public key. -/
abbrev XMSSPubkey := Vector UInt8 36

/-- PQ `XMSSSignatures`: the XMSS signatures of the attesters of an attestation, one per element.

The limit allows one signature for each position in all committees of a slot.

Its bytes are the signatures concatenated.

So a length that is not a whole number of signatures does not decode. -/
abbrev XMSSSignatures (preset : Preset) := LimitedProgressiveList XMSSSignature
  (preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)

/-- The signature of an attestation and of its indexed form at a fork.

Before PQ it is one aggregate BLS signature.

From PQ it is the list of XMSS signatures of the attesters, in the order of their indices. -/
def AttestationSignature (preset : Preset) (fork : Fork) : Type :=
  if .pq ≤ fork then XMSSSignatures preset else BLSSignature

instance {preset : Preset} {fork : Fork} : SszType (AttestationSignature preset fork) :=
  inferInstanceAs (SszType (if .pq ≤ fork then _ else _))

/-- Before PQ: the aggregate BLS signature that an attestation signature is. -/
def AttestationSignature.bls {preset : Preset} {fork : Fork} (before : fork < .pq)
    (signature : AttestationSignature preset fork) : BLSSignature :=
  cast (ite_eq_right (Nat.not_le_of_lt before)) signature

/-- From PQ: the list of XMSS signatures that an attestation signature is. -/
def AttestationSignature.xmss {preset : Preset} {fork : Fork} (pq : .pq ≤ fork)
    (signature : AttestationSignature preset fork) : XMSSSignatures preset :=
  cast (ite_eq_left pq) signature

/-- Before PQ: an aggregate BLS signature as an attestation signature. -/
def AttestationSignature.ofBls {preset : Preset} {fork : Fork} (before : fork < .pq)
    (signature : BLSSignature) : AttestationSignature preset fork :=
  cast (ite_eq_right (Nat.not_le_of_lt before)).symm signature

/-- An aggregate vote of validators, with one bit for each validator that signed. -/
structure Attestation (preset : Preset) (fork : Fork) where
  /-- One bit for each member of the committees, in committee order, set when it signed. -/
  aggregationBits : LimitedForkBitlist .glamsterdam fork (maxAttesters preset fork)
  /-- What the validators vote for. -/
  data : AttestationData
  /-- The signature of the validators whose bit is set.

  Before PQ it is their aggregate, and from PQ one signature each, in the order of their indices. -/
  signature : AttestationSignature preset fork
  /-- From Electra: one bit for each committee of the slot, set when it takes part. -/
  committeeBits : Since .pectra fork (Bitvector preset.MAX_COMMITTEES_PER_SLOT.toNat)

namespace Attestation

/-- The names of the fields of an attestation at a fork, in their order. -/
def names (fork : Fork) : List String :=
  ["aggregation_bits", "data", "signature"] ++ sinceNames .pectra fork ["committee_bits"]

/-- From Gloas: the layout of an attestation, its four fields in their order. -/
def activeFields : List Bool := [true, true, true, true]

instance {preset : Preset} {fork : Fork} : SszType (Attestation preset fork) :=
  .forkContainer .glamsterdam fork activeFields (names fork)
    (fun a => (a.aggregationBits, a.data, a.signature, a.committeeBits))
    (fun (aggregationBits, data, signature, committeeBits) =>
      ⟨aggregationBits, data, signature, committeeBits⟩)

end Attestation

/-- An attestation with the indices of the validators that signed, in place of their bits. -/
structure IndexedAttestation (preset : Preset) (fork : Fork) where
  /-- The indices of the validators that signed. -/
  attestingIndices : LimitedForkList .glamsterdam fork ValidatorIndex (maxAttesters preset fork)
  /-- What the validators vote for. -/
  data : AttestationData
  /-- The signature of those validators: before PQ their aggregate, from PQ one each in order. -/
  signature : AttestationSignature preset fork

/-- From Gloas: the layout of an indexed attestation, its three fields in their order. -/
def IndexedAttestation.activeFields : List Bool := [true, true, true]

instance {preset : Preset} {fork : Fork} : SszType (IndexedAttestation preset fork) :=
  .forkContainer .glamsterdam fork IndexedAttestation.activeFields
    ["attesting_indices", "data", "signature"]
    (fun a => (a.attestingIndices, a.data, a.signature))
    (fun (attestingIndices, data, signature) => ⟨attestingIndices, data, signature⟩)

/-- Evidence that validators signed two attestations that Casper FFG forbids together. -/
structure AttesterSlashing (preset : Preset) (fork : Fork) where
  /-- The first attestation. -/
  attestation1 : IndexedAttestation preset fork
  /-- The second attestation. -/
  attestation2 : IndexedAttestation preset fork

instance {preset : Preset} {fork : Fork} : SszType (AttesterSlashing preset fork) :=
  .container ["attestation_1", "attestation_2"] (fun s => (s.attestation1, s.attestation2))
    (fun (attestation1, attestation2) => ⟨attestation1, attestation2⟩)

/-- An aggregate that a validator selected as aggregator publishes, with its proof of selection. -/
structure AggregateAndProof (preset : Preset) (fork : Fork) where
  /-- The aggregator. -/
  aggregatorIndex : ValidatorIndex
  /-- The aggregate attestation. -/
  aggregate : Attestation preset fork
  /-- The signature of the slot by the aggregator, which shows that it was selected. -/
  selectionProof : BLSSignature

instance {preset : Preset} {fork : Fork} : SszType (AggregateAndProof preset fork) :=
  .container ["aggregator_index", "aggregate", "selection_proof"]
    (fun a => (a.aggregatorIndex, a.aggregate, a.selectionProof))
    (fun (aggregatorIndex, aggregate, selectionProof) =>
      ⟨aggregatorIndex, aggregate, selectionProof⟩)

/-- An aggregate and its proof, with the signature of the aggregator. -/
structure SignedAggregateAndProof (preset : Preset) (fork : Fork) where
  /-- The aggregate and its proof. -/
  message : AggregateAndProof preset fork
  /-- The signature of the message by the aggregator. -/
  signature : BLSSignature

instance {preset : Preset} {fork : Fork} : SszType (SignedAggregateAndProof preset fork) :=
  .container ["message", "signature"] (fun s => (s.message, s.signature))
    (fun (message, signature) => ⟨message, signature⟩)

/-- From Gloas: an attestation of Fulu in its Gloas form, with the same bits and fields. -/
def Attestation.upgradeToGloas {preset : Preset} (pre : Attestation preset .fusaka) :
    Attestation preset .glamsterdam where
  -- The limit is the same at both forks, since both are from Electra.
  aggregationBits := ⟨pre.aggregationBits.bits, pre.aggregationBits.bound⟩
  data := pre.data
  signature := pre.signature
  committeeBits := fun _ => pre.committeeBits (by decide)

/-- From Gloas: an indexed attestation of Fulu in its Gloas form, with the same indices. -/
def IndexedAttestation.upgradeToGloas {preset : Preset} (pre : IndexedAttestation preset .fusaka) :
    IndexedAttestation preset .glamsterdam where
  -- The limit is the same at both forks, since both are from Electra.
  attestingIndices := ⟨pre.attestingIndices.data, pre.attestingIndices.bound⟩
  data := pre.data
  signature := pre.signature

/-- From Gloas: an attester slashing of Fulu in its Gloas form. -/
def AttesterSlashing.upgradeToGloas {preset : Preset} (pre : AttesterSlashing preset .fusaka) :
    AttesterSlashing preset .glamsterdam where
  attestation1 := pre.attestation1.upgradeToGloas
  attestation2 := pre.attestation2.upgradeToGloas

/-- From Electra: the vote of one validator, as it travels before aggregation. -/
structure SingleAttestation where
  /-- The committee of the validator. -/
  committeeIndex : CommitteeIndex
  /-- The validator. -/
  attesterIndex : ValidatorIndex
  /-- What the validator votes for. -/
  data : AttestationData
  /-- The signature of the validator. -/
  signature : BLSSignature
  deriving DecidableEq, Repr

instance : SszType SingleAttestation :=
  .container ["committee_index", "attester_index", "data", "signature"]
    (fun a => (a.committeeIndex, a.attesterIndex, a.data, a.signature))
    (fun (committeeIndex, attesterIndex, data, signature) =>
      ⟨committeeIndex, attesterIndex, data, signature⟩)

/-- From PQ: a subnet vote carries one XMSS signature. -/
structure SingleAttestationPq where
  committeeIndex : CommitteeIndex
  attesterIndex : ValidatorIndex
  data : AttestationData
  signature : XMSSSignature

instance : SszType SingleAttestationPq :=
  .container ["committee_index", "attester_index", "data", "signature"]
    (fun a => (a.committeeIndex, a.attesterIndex, a.data, a.signature))
    (fun (committeeIndex, attesterIndex, data, signature) =>
      ⟨committeeIndex, attesterIndex, data, signature⟩)

end EthLib.Consensus
