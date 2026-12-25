module

public import EthLib.Cryptography.Xmss.SingleTree

/-!
# Single-tree leanXMSS key generation and signing

The signer whose signatures `SingleTree.verify` checks: one tree of height 32 over WOTS+C keys.

A secret key is a 32-byte seed.

SHAKE256 of the seed gives the public parameter, the randomizer secret and every chain start.

The specification's key covers all `2^32` leaf indices, so building it hashes `2^32` one-time keys.

A key can also be pruned to a range of leaf indices.

The library prunes only to the first `2^b` of them, as the consensus test keys are.

A node with no leaf of the range below it is then a surrogate, derived from the seed.

A pruned key and the full key of one seed have different public parameters and public keys.

Signing is deterministic: the randomizer is the least admissible trial from a first randomizer.

The randomizer secret, the message and the leaf index give the first randomizer.

Source: py-lean-pq [`0.26.0`][pypi], built from leanVM `bindings-v0.26.0` (5693a0f89).

Its crate `lean_xmss` holds the rules: `key_values` and `first_randomizer` in `hash.rs`.

The others are `wots_sign` in `wots.rs`, `node_or_surrogate` and `Tree::path` in `tree.rs`.

The last is `sign` in `scheme.rs`.

[pypi]: https://pypi.org/project/py-lean-pq/0.26.0/
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.SingleTree

open Base Base.ByteOrder

/-- A secret key: the seed of every derivation. -/
abbrev Seed := Vector UInt8 32

/-- The leaf indices that a key signs at, from `first` to `last`. -/
structure KeyLeaves where
  /-- The first leaf index of the key. -/
  first : UInt32
  /-- The last leaf index of the key. -/
  last : UInt32
  /-- The range holds at least one leaf index. -/
  ordered : first ≤ last

/-- Every leaf index: the leaves of the specification's key. -/
def KeyLeaves.all : KeyLeaves := ⟨0, 0xFFFFFFFF, by decide⟩

/-- Whether a leaf index is in the range. -/
def KeyLeaves.contains (leaves : KeyLeaves) (e : Nat) : Bool :=
  decide (leaves.first.toNat ≤ e ∧ e ≤ leaves.last.toNat)

/-- The address types of the derivations: the chain starts, the surrogate nodes, the key values. -/
def ADRS_WOTS_PRF : UInt8 := 5

@[inherit_doc ADRS_WOTS_PRF]
def ADRS_SURROGATE : UInt8 := 8

@[inherit_doc ADRS_WOTS_PRF]
def ADRS_KEYS : UInt8 := 9

/-- The randomizer trials allowed per signature. -/
def MAX_RANDOMIZER_TRIALS : Nat := 2 ^ 32

/-- The public parameter `P` and the randomizer secret `SK.prf` of the key of a seed over a range.

They are the first 20 and the next 32 bytes of SHAKE256 of one input.

The input is `"leanXMSS" | 0^4 | BE32(first) | BE32(last) | ADRSc(KEYS) | S`. -/
def keyValues (seed : Seed) (leaves : KeyLeaves) : Digest × Vector UInt8 32 :=
  -- The 20-byte prefix stands where `P` stands in a tweakable hash.
  let pre := "leanXMSS".toUTF8 ++ ByteArray.mk #[0, 0, 0, 0]
    ++ bytesOfVector (toBE 4 leaves.first.toNat) ++ bytesOfVector (toBE 4 leaves.last.toNat)
  let out := Hash.Keccak.shake256Vector (pre ++ address ADRS_KEYS 0 0 0 ++ bytesOfVector seed) 52
  (Vector.ofFn fun i => out[i.val], Vector.ofFn fun i => out[20 + i.val])

/-- The `count` digests of SHAKE256 of `P | A | S`, for the address `A` of one derivation. -/
def secrets (publicParam : Digest) (seed : Seed) (kind : UInt8) (keyPair word2 word3 : UInt32)
    (count : Nat) : Vector Digest count :=
  let out := Hash.Keccak.shake256Vector
    (bytesOfVector publicParam ++ address kind keyPair word2 word3 ++ bytesOfVector seed)
    (20 * count)
  Vector.ofFn fun i => Vector.ofFn fun k =>
    out[20 * i.val + k.val]'(by have := i.isLt; have := k.isLt; omega)

/-- The 80 chain starts of one-time key `e`. -/
def wotsSecrets (publicParam : Digest) (seed : Seed) (e : UInt32) : Vector Digest 80 :=
  secrets publicParam seed ADRS_WOTS_PRF e 0 0 80

/-- The leaf of one-time key `e`: the hash of the ends of its chains, each walked from its start. -/
def oneTimeLeaf (publicParam : Digest) (seed : Seed) (e : UInt32) : Digest :=
  let starts := wotsSecrets publicParam seed e
  let ends := Vector.ofFn fun i =>
    (chain (m := Id) digest publicParam e i 0 3 (by omega) starts[i]).run
  (leafHash (m := Id) digest publicParam e ends).run

/-- Surrogate node `j` of a level: the first 20 bytes of SHAKE256 of `P | ADRSc(SURROGATE) | S`. -/
def surrogate (publicParam : Digest) (seed : Seed) (level j : Nat) : Digest :=
  (secrets publicParam seed ADRS_SURROGATE 0 (UInt32.ofNat level) (UInt32.ofNat j) 1)[0]

/-- Whether node `j` of a level has a leaf of the range below it.

These nodes run from the node above the range's first leaf to the node above its last leaf. -/
def KeyLeaves.covers (leaves : KeyLeaves) (level j : Nat) : Prop :=
  leaves.first.toNat / 2 ^ level ≤ j ∧ j ≤ leaves.last.toNat / 2 ^ level

instance (leaves : KeyLeaves) (level j : Nat) : Decidable (leaves.covers level j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Node `j` of a level of the key's tree.

It is real when a leaf of the range is below it: a leaf on level 0, else the hash of its children.

Otherwise it is a surrogate.

The full key's tree has no surrogate. -/
def node (publicParam : Digest) (seed : Seed) (leaves : KeyLeaves) : (level j : Nat) → Digest
  | 0, j =>
    if leaves.covers 0 j then oneTimeLeaf publicParam seed (UInt32.ofNat j)
    else surrogate publicParam seed 0 j
  | level + 1, j =>
    if leaves.covers (level + 1) j then
      (nodeHash (m := Id) digest publicParam ⟨level + 1, j⟩
        (node publicParam seed leaves level (2 * j))
        (node publicParam seed leaves level (2 * j + 1))).run
    else surrogate publicParam seed (level + 1) j

/-- The public key of a seed's key over a range: its public parameter and the root of its tree. -/
def publicKey (seed : Seed) (leaves : KeyLeaves) : PublicKey :=
  let publicParam := (keyValues seed leaves).1
  ⟨node publicParam seed leaves 32 0, publicParam⟩

/-- The path of leaf `e`: on each level from the leaves up, the sibling of the node above `e`. -/
def path (publicParam : Digest) (seed : Seed) (leaves : KeyLeaves) (e : Nat) : Vector Digest 32 :=
  Vector.ofFn fun z => node publicParam seed leaves z.val (e / 2 ^ z.val ^^^ 1)

/-- The randomizer `base + c`, the 20 bytes read big-endian, modulo `2^160`. -/
def randomizerPlus (base : Digest) (c : Nat) : Digest :=
  toBE 20 ((ofBE base.toList + c) % 2 ^ 160)

/-- `PRF_msg`, the first randomizer of a signature of a message at leaf index `e`.

It is the first 20 bytes of `Keccak-256(SK.prf | P | FRAME | M | BE32(e))`. -/
def firstRandomizer (skPrf : Vector UInt8 32) (publicParam : Digest) (e : UInt32)
    (message : Message) : Digest :=
  digest (bytesOfVector skPrf ++ bytesOfVector publicParam ++ frameMessage message
    ++ bytesOfVector (toBE 4 e.toNat))

/-- The one-time signature by key `e`: the least admissible randomizer, and the chain values.

The trials count up from the first randomizer.

A trial is admissible when the digest it gives is a codeword.

Each chain is walked from its start up to the codeword's digit.

Returns nothing when no trial below `MAX_RANDOMIZER_TRIALS` is admissible. -/
def oneTimeSign (key : PublicKey) (seed : Seed) (skPrf : Vector UInt8 32) (e : UInt32)
    (message : Message) : Option (Digest × Vector Digest 80) :=
  let base := firstRandomizer skPrf key.publicParam e message
  let starts := wotsSecrets key.publicParam seed e
  -- The least admissible trial, and the codeword its digest gives.
  let found := (Wots.findFirst (m := Id) (randomizerPlus base)
    (fun randomizer => codeword? <$> messageDigest (m := Id) digest key e message randomizer)
    0 MAX_RANDOMIZER_TRIALS).run
  found.map fun (randomizer, x) =>
    (randomizer, Vector.ofFn fun i =>
      (chain (m := Id) digest key.publicParam e i 0 x[i].val (by have := x[i].isLt; omega)
        starts[i]).run)

/-- `Sign`: the signature of a message at leaf index `e` by the key of a seed over a range.

The message digest reads the root of the key's tree, which the leaf and its path climb to.

Returns nothing when `e` is outside the range, or when no randomizer trial is admissible.

It does not record the leaf: the caller must never sign two messages at one leaf. -/
def sign (seed : Seed) (leaves : KeyLeaves) (e : UInt32) (message : Message) :
    Option Signature :=
  if leaves.contains e.toNat then
    let values := keyValues seed leaves
    let siblings := path values.1 seed leaves e.toNat
    -- The root of the tree, climbed to from the leaf along its path.
    let root := (Merkle.climb (nodeHash (m := Id) digest values.1) ⟨0, e.toNat⟩
      (oneTimeLeaf values.1 seed e) siblings.toList).run
    (oneTimeSign ⟨root, values.1⟩ seed values.2 e message).map fun (randomizer, chainValues) =>
      ⟨e, randomizer, chainValues, siblings⟩
  else none

/-- The wire bytes of a signature, as a vector of its 2264 bytes. -/
def signatureBytes (sig : Signature) : Vector UInt8 2264 :=
  toBE 4 sig.leafIndex.toNat ++ sig.randomizer ++ sig.chainValues.flatten ++ sig.path.flatten

end EthLib.Cryptography.Xmss.SingleTree
