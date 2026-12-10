module

public import EthLib.Base.Uint64
public import EthLib.Consensus.Types
public import EthLib.Consensus.Vrf

/-!
# `Consensus.HonestVrf`

From PQ, the tree of secrets that an honest validator derives from a secret 32-byte seed.

Each batch of 1024 secrets comes from one SHAKE256 stream.

The stream hashes `VRF_SECRET`, the seed and the 8-byte little-endian batch number.

The VRF root is the root of that tree, and the reveal of a slot is its secret with its branch.

[PQ validator duties][pq] specifies `compute_vrf_secret` and the tree.

[pq]: https://github.com/ethlabs-org/consensus-specs/blob/32f1f010f73fde5ac5cfa3e983828cf42fb2fc35/specs/_features/pq/validator.md#new-compute_vrf_secret
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- The bytes `VRF_SECRET` in ASCII, hashed before the seed of a secret. -/
def VRF_SECRET_DOMAIN : ByteArray := "VRF_SECRET".toUTF8

/-- The secret at an index of the tree of a seed. -/
def computeVrfSecret (vrfSeed : Bytes32) (index : UInt64) : Vector UInt8 36 :=
  let batch := index.toNat / 1024
  let offset := 36 * (index.toNat % 1024)
  let data := VRF_SECRET_DOMAIN ++ packBytes vrfSeed ++ packBytes (ByteOrder.toLE 8 batch)
  -- Read only through the end of the requested secret.
  let secrets := Cryptography.Hash.Keccak.shake256 data (offset + 36)
  Vector.ofFn fun i => secrets[offset + i.val]'(Nat.add_lt_add_left i.isLt offset)

/-- The leaves of the tree of a seed: leaf `j` commits to the secret at `j`.

An index from `2^64` wraps; the root and the reveals read no such leaf. -/
def vrfLeaves (vrfSeed : Bytes32) (j : Nat) : Id VRFRoot :=
  computeVrfLeaf (computeVrfSecret vrfSeed (UInt64.ofNat j)) (UInt64.ofNat j)

/-- The hash of a node of the tree of a seed, the same at every position. -/
def vrfNodeHash (_ : Cryptography.Merkle.Position) (left right : VRFRoot) : Id VRFRoot :=
  hashVrfChildren left right

/-- The node at an index, some levels above the leaves of the tree of a seed.

It fails when a leaf below the node has an index of `2^64` or more. -/
def computeVrfNode (vrfSeed : Bytes32) (height index : UInt64) : Except ArithError VRFRoot :=
  -- The leaves below node `i` at height `h` run from `i * 2^h` to `(i + 1) * 2^h - 1`.
  --
  -- A height above 64 fails before its power is computed.
  if height.toNat ≤ 64 ∧ (index.toNat + 1) * 2 ^ height.toNat ≤ 2 ^ 64 then
    -- `X_{0,j} = leaf(secret(j), j)` and `X_{h+1,i} = H(X_{h,2i} || X_{h,2i+1})`.
    .ok (Cryptography.Merkle.node vrfNodeHash (vrfLeaves vrfSeed)
      ⟨height.toNat, index.toNat⟩).run
  else .error .overflow

/-- The VRF root of a seed: the root of its tree, `VRF_TREE_DEPTH` levels above the leaves. -/
def computeVrfRoot (vrfSeed : Bytes32) : VRFRoot :=
  (Cryptography.Merkle.root vrfNodeHash (vrfLeaves vrfSeed) VRF_TREE_DEPTH.toNat).run

/-- The reveal of a slot: its secret, then the branch of its leaf in the tree of a seed.

The branch holds the sibling of each ancestor of the leaf, from the leaf up.

The leaf is at the index of the slot. -/
def computeVrfProof (vrfSeed : Bytes32) (slot : Slot) : VRFProof :=
  -- At height `h < 32`, the sibling is node `floor(slot / 2^h) XOR 1`.
  let branch := (Cryptography.Merkle.path vrfNodeHash (vrfLeaves vrfSeed) VRF_TREE_DEPTH.toNat
    slot.toNat).run
  -- The secret of the slot, then the branch.
  (#v[computeVrfSecret vrfSeed slot] ++ branch).cast (Nat.add_comm 1 _)

end EthLib.Consensus
