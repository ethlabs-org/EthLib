module

public import EthLib.Base.ByteOrder
public import EthLib.Base.Bytes
public import EthLib.Base.ListEq
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Hash.Keccak.Shake
public import EthLib.Cryptography.Merkle.Tree
public import EthLib.Consensus.DepositPubkey

/-!
# `Consensus.Vrf`

From PQ, each validator commits to a Merkle tree of secrets, one leaf per slot, by its VRF root.

A proposer reveals the secret of its slot with the branch of its leaf, in place of a BLS reveal.

Each tree hash is 40 bytes from SHAKE256, and each index is 8 bytes, little-endian.

The PQ beacon chain specifies `compute_vrf_leaf` and `is_valid_vrf_proof`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- The depth of the tree of a VRF root: `2^32` leaves. -/
def VRF_TREE_DEPTH : UInt64 := 32

/-- The bytes `VRF_LEAF` in ASCII, hashed before the secret of a leaf. -/
def VRF_LEAF_DOMAIN : ByteArray := "VRF_LEAF".toUTF8

/-- A reveal: the secret of a slot, then the branch of its leaf, from the leaf up. -/
abbrev VRFProof := Vector (Vector UInt8 40) (VRF_TREE_DEPTH.toNat + 1)

/-- The leaf at an index of a tree of secrets, which commits to the secret and to the index.

So two leaves of one tree hash different bytes, even when their secrets are equal. -/
def computeVrfLeaf (secret : Vector UInt8 40) (index : UInt64) : VRFRoot :=
  Cryptography.Hash.Keccak.shake256Vector
    (VRF_LEAF_DOMAIN ++ bytesOfVector secret ++ bytesOfVector (ByteOrder.toLE 8 index.toNat)) 40

/-- The node of a tree of secrets above two children: the hash of the left one, then the right. -/
def hashVrfChildren (left right : VRFRoot) : VRFRoot :=
  Cryptography.Hash.Keccak.shake256Vector (bytesOfVector left ++ bytesOfVector right) 40

/-- Whether a reveal opens, under a VRF root, the leaf at the index of a slot.

The leaf commits to the whole slot, and the low 32 bits of the slot choose the path. -/
def isValidVrfProof (vrfRoot : VRFRoot) (slot : UInt64) (proof : VRFProof) : Bool :=
  -- The leaf of the secret `proof_0` at index `slot`.
  let leaf := computeVrfLeaf proof[0] slot
  -- For each height `h < 32`, with `H` the 40-byte SHAKE256 hash:
  --
  -- `v = H(proof_(h+1) || v)` if bit `h` of the slot is 1, else `v = H(v || proof_(h+1))`.
  let rebuilt := (Cryptography.Merkle.climb (m := Id)
    (fun _ left right => hashVrfChildren left right) ⟨0, slot.toNat⟩ leaf (proof.toList.drop 1)).run
  -- The reveal is valid when the climb ends at the VRF root, compared through their lists.
  Base.vectorBEq rebuilt vrfRoot

end EthLib.Consensus
