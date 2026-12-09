module

public import EthLib.Cryptography.Xmss.Tree
public import EthLib.Cryptography.Xmss.Verify

/-!
# A model of the honest leanXMSS signer

`KeyGen` and `Sign` of leanXMSS, the signer that `Verify` checks.

It is a model, so it lives in the proof library and no specification imports it.

Its key form is the model's own: a secret key is the public parameter and the scheme's seed, from
which the signer derives every chain start and every randomizer base.

How the public parameter is derived from the seed, and the spec's `Bytes32` key, are not modelled.

Its leaf index is the 32-bit `LeafIndex` of `Verify`.

Source: the leanXMSS specification draft, sections "Key generation" and "Signing".
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.HonestSigner

open EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

/-- What a signer keeps: the public parameter and the scheme's seed `S`. -/
structure SecretKey where
  /-- The public parameter every hash of this key is made under. -/
  publicParam : PublicParam
  /-- The seed of every derivation. -/
  seed : Seed

variable {m : Type → Type} [Monad m] (H : Array UInt64 → m Lanes4)

/-- `KeyGen` over a hash `H`: the public key of a secret key, with the root `X^1_{16,0}`.

It builds the whole top tree, whose leaves are the top one-time keys. -/
def keyGenWith (sk : SecretKey) : m PublicKey := do
  let root ← node H sk.publicParam (seedPrf H sk.seed) .top LAYER_HEIGHT 0
  return ⟨root, sk.publicParam⟩

/-- One layer's signature by one-time key `e`: its one-time signature and its path.

Returns nothing when the randomizer search finds no codeword. -/
def layerSign (publicParam : PublicParam) (prf : SeedPrf m) (layer : Layer) (e : Nat)
    (msg : Array UInt64) : m (Option LayerSignature) := do
  let some (randomizer, chainValues) ← otsSign H publicParam prf layer (UInt32.ofNat e) msg
    | return none
  let path ← path H publicParam prf layer e
  return some ⟨randomizer, chainValues, path⟩

/-- `Sign(sk, idx, m)` over a hash `H`: the signature of a message at a leaf index.

- The bottom key `idx` signs the message, and its path reaches bottom tree `b`'s root.
- The top key `b` signs that root, and its path reaches the top root.

Here `b = floor(idx / 2^16)`.

Returns nothing when either randomizer search finds no codeword.

It does not record the leaf: the caller must never sign two messages at one leaf. -/
def signWith (sk : SecretKey) (idx : LeafIndex) (msg : Message) : m (Option Signature) := do
  let prf := seedPrf H sk.seed
  let some bottom ← layerSign H sk.publicParam prf .bottom idx.toNat msg.toArray
    | return none
  let bottomRoot ← node H sk.publicParam prf .bottom LAYER_HEIGHT (bottomTree idx)
  let some top ← layerSign H sk.publicParam prf .top (bottomTree idx) bottomRoot.toArray
    | return none
  return some ⟨idx, bottom, top⟩

/-- `KeyGen`, with Keccak-256. -/
def keyGen (sk : SecretKey) : PublicKey :=
  (keyGenWith hashId sk).run

/-- `Sign(sk, idx, m)`, with Keccak-256. -/
def sign (sk : SecretKey) (idx : LeafIndex) (msg : Message) : Option Signature :=
  (signWith hashId sk idx msg).run

end EthLib.Cryptography.Xmss.HonestSigner
