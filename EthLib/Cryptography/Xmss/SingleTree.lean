module

public import EthLib.Base.Bytes
public import EthLib.Base.ByteOrder
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Hash.Keccak.Shake
public import EthLib.Cryptography.HashSig
public import EthLib.Cryptography.Merkle.Tree
public import EthLib.Cryptography.Wots

/-!
# Single-tree leanXMSS verification

Source: leanVM [`bindings-v0.26.0`][leanvm] (5693a0f89), the crate `lean_xmss`.

Its `lib.rs` fixes the parameters, `hash.rs` the tweakable hash and `scheme.rs` the encodings.

py-lean-pq 0.26.0 is built from it.

[leanvm]: https://github.com/leanEthereum/leanVM/tree/5693a0f899bf77f02e59c567e88c8ac22302555a/crates/lean_xmss/src
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.SingleTree

open Base Base.ByteOrder

abbrev Digest := Vector UInt8 20
abbrev Message := Vector UInt8 40
abbrev ChainIndex := Fin 80
abbrev Digit := Fin 4

/-- The public key, serialized as the public parameter followed by the tree root. -/
structure PublicKey where
  root : Digest
  publicParam : Digest
  deriving DecidableEq

/-- One WOTS+C signature and its path in the height-32 tree. -/
structure Signature where
  leafIndex : UInt32
  randomizer : Digest
  chainValues : Vector Digest 80
  path : Vector Digest 32
  deriving DecidableEq

/-- Encode the variable fields of an address after the zero layer and tree fields. -/
def address (kind : UInt8) (keyPair word2 word3 : UInt32) : ByteArray :=
  bytesOfVector (Vector.replicate 9 0) ++ ByteArray.mk #[kind]
    ++ bytesOfVector (toBE 4 keyPair.toNat) ++ bytesOfVector (toBE 4 word2.toNat)
    ++ bytesOfVector (toBE 4 word3.toNat)

/-- The fixed Pure SLH-DSA context and the message, framed as in step 2. -/
def frameMessage (message : Message) : ByteArray :=
  -- The context has 18 bytes: the name of the scheme, then 3 zero bytes.
  ByteArray.mk #[0, 18] ++ "leanXMSS:160-v1".toUTF8 ++ ByteArray.mk #[0, 0, 0]
    ++ bytesOfVector message

variable {m : Type → Type} [Monad m] (H : ByteArray → m Digest)

/-- Hash an addressed payload under the key's public parameter. -/
def th (publicParam : Digest) (kind : UInt8) (e word2 word3 : UInt32)
    (payload : ByteArray) : m Digest :=
  H (bytesOfVector publicParam ++ address kind e word2 word3 ++ payload)

/-- Extract the 80 base-4 digits in most-significant-first order within each byte. -/
def digits (digest : Digest) : Vector Digit 80 :=
  Vector.ofFn fun i =>
    let b := digest[i.val / 4]'(by have := i.isLt; omega)
    ⟨b.toNat / 2 ^ (6 - 2 * (i.val % 4)) % 4, Nat.mod_lt _ (by decide)⟩

/-- A digest forms a codeword exactly when its digit sum is 160. -/
def codeword? (digest : Digest) : Option (Vector Digit 80) :=
  let x := digits digest
  if x.foldl (fun sum digit => sum + digit.val) 0 == 160 then some x else none

/-- The digest a one-time key signs under one randomizer. -/
def messageDigest (key : PublicKey) (e : UInt32) (message : Message)
    (randomizer : Digest) : m Digest :=
  H (bytesOfVector randomizer ++ bytesOfVector key.publicParam ++ bytesOfVector key.root
    ++ frameMessage message ++ bytesOfVector (toBE 4 e.toNat))

/-- A chain step names both the chain and the current position in its address. -/
def chainStep (publicParam : Digest) (e : UInt32) (i : ChainIndex) (position : Fin 3)
    (value : Digest) : m Digest :=
  th H publicParam 0 e (UInt32.ofNat i.val) (UInt32.ofNat position.val) (bytesOfVector value)

/-- Walk a chain without stepping past its end at position 3. -/
def chain (publicParam : Digest) (e : UInt32) (i : ChainIndex) (start steps : Nat)
    (bound : start + steps ≤ 3) (value : Digest) : m Digest :=
  Wots.chain (chainStep H publicParam e i) start steps bound value

/-- The leaf hash concatenates the ends in chain order. -/
def leafHash (publicParam : Digest) (e : UInt32) (ends : Vector Digest 80) : m Digest :=
  th H publicParam 1 e 0 0 (bytesOfVector ends.flatten)

/-- Hash the children of a node in left-to-right order. -/
def nodeHash (publicParam : Digest) (p : Merkle.Position) (left right : Digest) : m Digest :=
  th H publicParam 2 0 (UInt32.ofNat p.level) (UInt32.ofNat p.index)
    (bytesOfVector left ++ bytesOfVector right)

/-- Verify the WOTS+C codeword and climb from its recovered leaf to the public root. -/
def verifyWith (key : PublicKey) (message : Message) (sig : Signature) : m Bool := do
  let some x := codeword? (← messageDigest H key sig.leafIndex message sig.randomizer)
    | return false
  let ends ← HashSig.ofFnInOrder 80 fun i =>
    chain H key.publicParam sig.leafIndex i x[i] (3 - x[i].val)
      (by have := x[i].isLt; omega) sig.chainValues[i]
  let leaf ← leafHash H key.publicParam sig.leafIndex ends
  let root ← Merkle.climb (nodeHash H key.publicParam) ⟨0, sig.leafIndex.toNat⟩
    leaf sig.path.toList
  return decide (root = key.root)

/-- Keccak-256 truncated to the first 20 bytes. -/
def digest (bytes : ByteArray) : Digest :=
  let hash := Hash.Keccak.keccak256 bytes
  Vector.ofFn fun i => hash[i.val]'(Nat.lt_trans i.isLt (by decide))

/-- Verify at the leaf index carried by the signature. -/
def verify (key : PublicKey) (message : Message) (sig : Signature) : Bool :=
  (verifyWith (m := Id) digest key message sig).run

/-- Write the public parameter followed by the root. -/
def encodePublicKey (key : PublicKey) : ByteArray :=
  bytesOfVector key.publicParam ++ bytesOfVector key.root

/-- Write the leaf index, randomizer, chain values and path in their wire order. -/
def encodeSignature (sig : Signature) : ByteArray :=
  -- The leaf index is big-endian.
  bytesOfVector (toBE 4 sig.leafIndex.toNat) ++ bytesOfVector sig.randomizer
    ++ bytesOfVector sig.chainValues.flatten ++ bytesOfVector sig.path.flatten

/-- Read the public parameter and the root of a key after checking the whole length. -/
def decodePublicKey (bytes : ByteArray) : Option PublicKey :=
  if h : bytes.size = 40 then
    some {
      publicParam := readBytes bytes 0 20 (by omega)
      root := readBytes bytes 20 20 (by omega) }
  else none

/-- Read the leaf index, randomizer, chain values and path in their wire order. -/
def decodeSignature (bytes : ByteArray) : Option Signature :=
  if h : bytes.size = 2264 then
    some {
      leafIndex := UInt32.ofNat (ofBE (readBytes bytes 0 4 (by omega)).toList)
      randomizer := readBytes bytes 4 20 (by omega)
      chainValues := Vector.ofFn fun i =>
        readBytes bytes (24 + 20 * i.val) 20 (by have := i.isLt; omega)
      path := Vector.ofFn fun i =>
        readBytes bytes (1624 + 20 * i.val) 20 (by have := i.isLt; omega) }
  else none

end EthLib.Cryptography.Xmss.SingleTree
