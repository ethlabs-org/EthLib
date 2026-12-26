module

public import EthLib.Consensus.Proofs.ReqResp.Messages

/-!
# Proofs: metadata versions around the switch to Izar

The Izar networking specification adds version 4, §GetMetaData v4, without the sync subnets.

It leaves the other conditions to Altair, whose transition names only versions 1 and 2.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Messages

open EthLib.Base
open EthLib.Consensus
open EthLib.Serialization.Ssz

/-- The version that a request uses: the first one of the asking node that the peer serves. -/
def agreedVersion (asked served : List Nat) : Option Nat :=
  asked.find? (served.contains ·)

/-- The metadata versions, 3 or 4, that a node serves at an epoch.

The Izar text gives neither `lead` nor `window`, so both are policies of the node.

Versions 1 and 2 are left out. -/
def servedMetadata (izarEpoch lead window epoch : Nat) : List Nat :=
  -- Version 3 is served until `window` epochs after the switch.
  --
  -- With `window = 0` it is dropped at the switch, as Altair allows for version 1.
  (if epoch < izarEpoch + window then [3] else []) ++
    -- Version 4 is served from `lead` epochs before the switch, as Altair allows for version 2.
    (if izarEpoch ≤ epoch + lead then [4] else [])

/-- The metadata versions, 3 or 4, that a node offers when it asks at an epoch, version 4 first. -/
def askedMetadata (izarEpoch lead epoch : Nat) (fallback : Bool) : List Nat :=
  -- Version 4 is offered from `lead` epochs before the switch.
  (if izarEpoch ≤ epoch + lead then [4] else []) ++
    -- Version 3 is offered before the switch, and with `fallback` after it too.
    (if epoch < izarEpoch ∨ fallback = true then [3] else [])

/-- **When two nodes near the switch have a common metadata version, for each serving time.**

Their clocks can differ, so each node has its own epoch. -/
theorem agreedVersion_isSome_iff {izarEpoch lead window asker responder : Nat} {fallback : Bool} :
    -- The peer serves a version that the asking node offers exactly when one of these holds.
    (agreedVersion (askedMetadata izarEpoch lead asker fallback)
        (servedMetadata izarEpoch lead window responder)).isSome = true ↔
      -- Both nodes run version 4 already.
      (izarEpoch ≤ asker + lead ∧ izarEpoch ≤ responder + lead) ∨
        -- The asking node still offers version 3, and the peer still serves it.
        ((asker < izarEpoch ∨ fallback = true) ∧ responder < izarEpoch + window) := by
  simp only [agreedVersion, askedMetadata, servedMetadata]
  repeat' split
  all_goals simp_all

/-- **A node that serves version 4 alone shares no version with a node that offers those of Heze.**

The policy is that the node dropped versions 1, 2 and 3, and not version 3 alone. -/
theorem agreedVersion_eq_none_of_dropped {asked : List Nat}
    -- The asking node knows only versions that Heze defines.
    (heze : ∀ version ∈ asked, version ∈ ReqRespProtocol.metadata.versions .hegota) :
    agreedVersion asked [4] = none := by
  refine List.find?_eq_none.mpr fun version offered => ?_
  have listed := heze version offered
  revert listed
  simp only [ReqRespProtocol.versions]
  simp +decide
  omega

/-- **When each node offers and serves every version of its fork, they share a metadata version.**

The policy is that a node keeps every version and offers the newest one first.

The one agreed is the newest version of the older fork. -/
theorem agreedVersion_versions {asker responder : Fork} :
    -- The version agreed is the last one that the older fork lists.
    agreedVersion (ReqRespProtocol.metadata.versions asker).reverse
        (ReqRespProtocol.metadata.versions responder) =
      (ReqRespProtocol.metadata.versions (if asker ≤ responder then asker else responder)).getLast?
    := by
  cases asker <;> cases responder <;> decide

/-- **No bytes are metadata of version 3 and of version 4.**

Version 3 has one byte more, for the sync committee subnets.

The text does not say what a node in Izar puts in that byte. -/
theorem metadata_v3_ne_v4 {config : Config} [NeZero config.ATTESTATION_SUBNET_COUNT.toNat]
    {old : MetaData config .fusaka} {new : MetaData config .pq} {oldBytes newBytes : ByteArray}
    (oldWritten : SszType.serialize old = .ok oldBytes)
    (newWritten : SszType.serialize new = .ok newBytes) :
    oldBytes ≠ newBytes := by
  intro same
  subst same
  -- The two sizes differ by the byte of the sync committee subnets.
  have oldSize := SszType.serialize_size
    (width := 8 + (config.ATTESTATION_SUBNET_COUNT.toNat.ceilDiv 8 + (1 + (8 + 0)))) rfl oldWritten
  have newSize := SszType.serialize_size
    (width := 8 + (config.ATTESTATION_SUBNET_COUNT.toNat.ceilDiv 8 + (8 + 0))) rfl newWritten
  omega

end EthLib.Consensus.Proofs.ReqResp.Messages
