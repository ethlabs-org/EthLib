module

public import EthLib.Cryptography.Proofs.Models.XmssHonestSigner
public import EthLib.Cryptography.Proofs.Merkle.Completeness
public import EthLib.Cryptography.Proofs.Xmss.Ots

/-!
# Proofs: an honest leanXMSS signature verifies

Correctness of leanXMSS: a signature made by the honest-signer model's `signWith` verifies.

It verifies under the key of the model's `keyGenWith`.

The statements hold for every hash `H`, in the identity monad, so also for Keccak-256.

The randomizer searches may fail, and then the signer returns nothing.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.HonestSigner

open EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable (H : Array UInt64 → Id Lanes4)

/-- An honest layer signature by key `e` leads to node `floor(e / 2^16)` on level 16 of its layer.

On the top layer that node is the root, and on the bottom layer it is a bottom tree's root. -/
theorem layerRoot_layerSign (publicParam : PublicParam) (prf : SeedPrf Id) (layer : Layer)
    (e : Nat) (msg : Array UInt64) {signature : LayerSignature}
    (signed : (layerSign H publicParam prf layer e msg).run = some signature) :
    (layerRoot H publicParam layer e msg signature).run =
      some (node H publicParam prf layer LAYER_HEIGHT (e / 2 ^ LAYER_HEIGHT)).run := by
  unfold layerSign at signed
  rw [Id.run_bind] at signed
  generalize hots : (otsSign H publicParam prf layer (UInt32.ofNat e) msg).run = ots at signed
  rcases ots with _ | ⟨randomizer, chainValues⟩
  · simp at signed
  simp only [Id.run_bind, Id.run_pure, Option.some.injEq] at signed
  subst signed
  -- The one-time signature leads to the key's leaf.
  have leaf := otsLeaf_otsSign H publicParam prf layer (UInt32.ofNat e) msg hots
  unfold layerRoot
  simp only [Id.run_bind, leaf, Id.run_pure, Option.some.injEq]
  -- The path climbs from that leaf to the node above it on level 16.
  exact Merkle.climb_path (nodeHash H publicParam layer) (leaves H publicParam prf layer)
    LAYER_HEIGHT e

/-- Correctness of leanXMSS over a hash `H`: a signature that the signer makes verifies.

The bottom signature leads to the root of bottom tree `b`, which the top key `b` signed.

The top signature leads to the top root, since `b < 2^16` for every leaf index. -/
theorem verifyWith_signWith (sk : SecretKey) (idx : LeafIndex) (msg : Message)
    {signature : Signature} (signed : (signWith H sk idx msg).run = some signature) :
    (verifyWith H (keyGenWith H sk).run msg signature).run = true := by
  unfold signWith at signed
  rw [Id.run_bind] at signed
  generalize hbottom : (layerSign H sk.publicParam (seedPrf H sk.seed) .bottom idx.toNat
    msg.toArray).run = bottom at signed
  rcases bottom with _ | bottom
  · simp at signed
  simp only [Id.run_bind] at signed
  generalize htop : (layerSign H sk.publicParam (seedPrf H sk.seed) .top (bottomTree idx)
    (node H sk.publicParam (seedPrf H sk.seed) .bottom LAYER_HEIGHT (bottomTree idx)).run.toArray
    ).run = top at signed
  rcases top with _ | top
  · simp at signed
  simp only [Id.run_pure, Option.some.injEq] at signed
  subst signed
  have first := layerRoot_layerSign H _ _ _ _ _ hbottom
  have second := layerRoot_layerSign H _ _ _ _ _ htop
  -- Bottom tree `b = floor(idx / 2^16)` is below `2^16`, so the top key's node is the root.
  have below : bottomTree idx / 2 ^ LAYER_HEIGHT = 0 := by
    unfold bottomTree
    have := idx.toNat_lt
    simp only [LAYER_HEIGHT] at *
    omega
  rw [below] at second
  -- The public key holds the parameter and the top root.
  have param : (keyGenWith H sk).run.publicParam = sk.publicParam := rfl
  have root : (keyGenWith H sk).run.root =
      (node H sk.publicParam (seedPrf H sk.seed) .top LAYER_HEIGHT 0).run := rfl
  unfold verifyWith
  simp only [Id.run_bind, param]
  rw [first]
  dsimp only
  rw [show idx.toNat / 2 ^ LAYER_HEIGHT = bottomTree idx from rfl, Id.run_bind, second]
  dsimp only
  rw [Id.run_pure, root]
  exact decide_eq_true rfl

/-- A signature that the signer makes carries the leaf index it was made at. -/
theorem signWith_leafIndex (sk : SecretKey) (idx : LeafIndex) (msg : Message)
    {signature : Signature} (signed : (signWith H sk idx msg).run = some signature) :
    signature.leafIndex = idx := by
  unfold signWith at signed
  rw [Id.run_bind] at signed
  generalize (layerSign H sk.publicParam (seedPrf H sk.seed) .bottom idx.toNat
    msg.toArray).run = bottom at signed
  rcases bottom with _ | bottom
  · simp at signed
  simp only [Id.run_bind] at signed
  generalize (layerSign H sk.publicParam (seedPrf H sk.seed) .top (bottomTree idx)
    (node H sk.publicParam (seedPrf H sk.seed) .bottom LAYER_HEIGHT (bottomTree idx)).run.toArray
    ).run = top at signed
  rcases top with _ | top
  · simp at signed
  simp only [Id.run_pure, Option.some.injEq] at signed
  rw [← signed]

/-- A signature that `sign` makes carries the leaf index it was made at. -/
theorem sign_leafIndex (sk : SecretKey) (idx : LeafIndex) (msg : Message) {signature : Signature}
    (signed : sign sk idx msg = some signature) : signature.leafIndex = idx :=
  signWith_leafIndex hashId sk idx msg signed

/-- Correctness of leanXMSS: a signature that `sign` makes verifies under `keyGen`. -/
theorem verify_sign (sk : SecretKey) (idx : LeafIndex) (msg : Message) {signature : Signature}
    (signed : sign sk idx msg = some signature) :
    verify (keyGen sk) msg signature = true :=
  verifyWith_signWith hashId sk idx msg signed

end EthLib.Cryptography.Xmss.HonestSigner
