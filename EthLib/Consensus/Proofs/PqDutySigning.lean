module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
public import EthLib.Cryptography.Xmss
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
public import EthLib.Cryptography.Proofs.Merkle.Completeness
import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Containers.Misc
import EthLib.Serialization.Proofs.Ssz.Typed.Root

/-!
# Proofs: an honest PQ attester signs its duty

From PQ an attester signs its attestation data with its leanXMSS key.

It signs the signing root of the data, under the attester domain of its target epoch.

`Cryptography/Xmss` verifies only, so this file builds leanXMSS signing from its parts.

`Signing.sign` signs with the bottom key of the leaf, then with the top key of its bottom tree.

`Signing.verify_sign` proves it correct: every signature it makes verifies under its public key.

A signer in general is given by its key material, its public key and its signing function.

`XmssSigner.Correct` is its correctness contract; `leanXmssSigner_correct` proves it for leanXMSS.

* `leanXmssVerify_encode`: on encoded keys and signatures, the byte verifier is the scheme verifier.
* `pqSignedDuty_constructPqSingleAttestation`: the canonical single of a duty is a signed duty.
  That needs the first registration of the attester to hold the signer's public key.
* `pqSignedDuty_leanXmss`: the same for the leanXMSS signer and the checks of the chain.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.Signing

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak

/-- In the identity monad, a vector computed in order is the vector of the values. -/
theorem ofFnInOrder_go_id {α : Type} {n : Nat} (f : Fin n → Id α) :
    ∀ (k : Nat) (acc : Array α) (h : acc.size + k = n),
      (HashSig.ofFnInOrder.go n f k acc h).run =
        ⟨acc ++ (Array.ofFn fun i : Fin k => (f ⟨acc.size + i.val, by omega⟩).run),
          by simp; omega⟩
  | 0, acc, h => by
    simp [HashSig.ofFnInOrder.go]
  | k + 1, acc, h => by
    have next := ofFnInOrder_go_id f k (acc.push (f ⟨acc.size, by omega⟩).run)
      (by simp only [Array.size_push]; omega)
    simp only [HashSig.ofFnInOrder.go, bind, Id.run] at next ⊢
    rw [next]
    congr 1
    apply Array.ext
    · simp; omega
    · intro i h1 h2
      simp only [Array.getElem_append, Array.getElem_push, Array.size_push, Array.getElem_ofFn]
      by_cases a : i < acc.size
      · simp [a, Nat.lt_succ_of_lt a]
      · by_cases b : i < acc.size + 1
        · simp only [a, b, ↓reduceDIte]
          congr 2
          omega
        · simp only [a, b, ↓reduceDIte]
          congr 2
          omega

theorem ofFnInOrder_id {α : Type} {n : Nat} (f : Fin n → Id α) :
    (HashSig.ofFnInOrder n f).run = Vector.ofFn fun i => (f i).run := by
  unfold HashSig.ofFnInOrder
  rw [ofFnInOrder_go_id]
  apply Vector.ext
  intro i hi
  simp

/-- In the identity monad, a walk from where another one stopped continues it. -/
theorem chain_chain_id {α : Type} {n : Nat} (step : Fin n → α → Id α) (a s1 : Nat) :
    ∀ (s2 : Nat) (b : Nat) (_ : b = a + s1) (h1 : a + s1 ≤ n) (h2 : b + s2 ≤ n)
      (h : a + (s1 + s2) ≤ n) (v : α),
      (Wots.chain step b s2 h2 (Wots.chain step a s1 h1 v).run).run =
        (Wots.chain step a (s1 + s2) h v).run
  | 0, b, _, h1, h2, h, v => by
    simp [Wots.chain]
  | s2 + 1, b, hb, h1, h2, h, v => by
    have before := chain_chain_id step a s1 s2 b hb h1 (by omega) (by omega) v
    simp only [Wots.chain, bind, Id.run] at before ⊢
    rw [before]
    subst hb
    congr 1
    ext
    show a + s1 + s2 = a + Nat.add s1 s2
    rw [Nat.add_eq, Nat.add_assoc]

/-- A walk depends on its number of steps only. -/
theorem chain_steps_congr {α : Type} {n : Nat} (step : Fin n → α → Id α) (a t t' : Nat)
    (h : a + t ≤ n) (h' : a + t' ≤ n) (same : t = t') (v : α) :
    (Wots.chain step a t h v).run = (Wots.chain step a t' h' v).run := by
  subst same
  rfl

/-- A search that found a trial found it by its test. -/
theorem findFirst_id {κ β : Type} (trial : Nat → κ) (test : κ → Id (Option β)) :
    ∀ (fuel c : Nat) {k : κ} {x : β},
      (Wots.findFirst trial test c fuel).run = some (k, x) → (test k).run = some x
  | 0, c, k, x, found => by simp [Wots.findFirst] at found
  | fuel + 1, c, k, x, found => by
    simp only [Wots.findFirst, bind, Id.run] at found
    split at found
    · rename_i y hy
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact hy
    · exact findFirst_id trial test fuel (c + 1) found

/-- A one-time signature leads back to the leaf of its key. -/
theorem otsLeaf_otsSign (publicParam : PublicParam) (prf : SeedPrf Id) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) {rho : Randomizer} {y : Vector Digest V}
    (signed : (otsSign hashId publicParam prf layer e msg).run = some (rho, y)) :
    (otsLeaf hashId publicParam layer e msg rho y).run =
      some (otsPublicLeaf hashId publicParam prf layer e).run := by
  simp only [otsSign, Internal.otsSignTrials, bind, Id.run] at signed
  split at signed
  rotate_left
  · simp [pure] at signed
  rename_i rho' x found
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at signed
  obtain ⟨rfl, rfl⟩ := signed
  -- The trial found is a codeword of the digest that the leaf recomputes.
  have codeword := findFirst_id _ _ _ _ found
  simp only [hashTrials, Functor.map, bind, Id.run, pure] at codeword
  have digest : (messageDigest hashId publicParam layer e msg rho').run =
      halfOf 0 (hash (thInput publicParam (.msg layer e) msg ++ rho'.toArray)) := by
    simp [messageDigest, th, thInput, Array.append_assoc, pureHash]
  have cw : codeword? (messageDigest hashId publicParam layer e msg rho') = some x := by
    rw [show messageDigest hashId publicParam layer e msg rho' =
      halfOf 0 (hash (thInput publicParam (.msg layer e) msg ++ rho'.toArray)) from digest]
    exact codeword
  simp only [otsLeaf, otsPublicLeaf, bind, Id.run, pure, cw]
  apply congrArg some
  apply congrArg (otsLeafHash hashId publicParam layer e)
  have flat : ∀ {α : Type} {n : Nat} (f : Fin n → Id α),
      HashSig.ofFnInOrder n f = (Vector.ofFn fun i => (f i).run : Vector α n) :=
    fun f => ofFnInOrder_id f
  simp only [flat, Id.run]
  apply congrArg Vector.ofFn
  funext i
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  have lt := x[i].isLt
  have key := chain_chain_id (chainStep hashId publicParam layer e i) 0 (x[i] : Nat)
    (CHAIN_LENGTH - 1 - x[i]) (x[i] : Nat) (by simp) (by simp [CHAIN_LENGTH] at lt ⊢; omega)
    (by simp [CHAIN_LENGTH] at lt ⊢; omega) (by simp [CHAIN_LENGTH] at lt ⊢; omega)
    ((chainStarts publicParam prf layer e).run)[i]
  unfold chain
  refine key.trans (chain_steps_congr _ _ _ _ _ _ ?_ _)
  simp [CHAIN_LENGTH] at lt ⊢
  omega

/-! ## Signing -/

/-- The secret material of a leanXMSS key: its seed and its public parameter. -/
structure Key where
  /-- The scheme seed `S`, from which every secret derives. -/
  seed : Seed
  /-- The public parameter every hash of the key is made under. -/
  publicParam : PublicParam

/-- The derivations of a key from its seed. -/
def Key.prf (key : Key) : SeedPrf Id :=
  seedPrf hashId key.seed

/-- The public key of a key: the root of its top tree, and its public parameter. -/
def Key.publicKey (key : Key) : PublicKey where
  root := (node hashId key.publicParam key.prf .top LAYER_HEIGHT 0).run
  publicParam := key.publicParam

/-- `Sign(sk, idx, m)`: the signature of a message at a leaf index.

The bottom key `idx` signs the message, and the top key `b` signs the root of bottom tree `b`.

Returns nothing when a one-time signature finds no codeword in its `2^32` trials. -/
def sign (key : Key) (idx : LeafIndex) (msg : Message) : Option Signature :=
  let pp := key.publicParam
  let b := bottomTree idx
  match (otsSign hashId pp key.prf .bottom (UInt32.ofNat idx.toNat) msg.toArray).run with
  | none => none
  | some (rho, y) =>
    -- The root of bottom tree `b`, which the top key signs.
    let bottomRoot := (node hashId pp key.prf .bottom LAYER_HEIGHT b).run
    match (otsSign hashId pp key.prf .top (UInt32.ofNat b) bottomRoot.toArray).run with
    | none => none
    | some (rho', y') =>
      some { leafIndex := idx
             bottom := ⟨rho, y, (path hashId pp key.prf .bottom idx.toNat).run⟩
             top := ⟨rho', y', (path hashId pp key.prf .top b).run⟩ }

/-- One layer's signature by key `e` leads to node `e / 2^16` on level 16 of its tree. -/
theorem layerRoot_otsSign (key : Key) (layer : Layer) (e : Nat) (msg : Array UInt64)
    {rho : Randomizer} {y : Vector Digest V}
    (signed : (otsSign hashId key.publicParam key.prf layer (UInt32.ofNat e) msg).run =
      some (rho, y)) :
    (layerRoot hashId key.publicParam layer e msg
      ⟨rho, y, (path hashId key.publicParam key.prf layer e).run⟩).run =
      some (node hashId key.publicParam key.prf layer LAYER_HEIGHT (e / 2 ^ LAYER_HEIGHT)).run := by
  have leaf := otsLeaf_otsSign key.publicParam key.prf layer (UInt32.ofNat e) msg signed
  unfold layerRoot
  dsimp only
  rw [Id.run_bind, leaf]
  dsimp only
  rw [Id.run_bind, Id.run_pure]
  apply congrArg some
  exact Merkle.climb_path (nodeHash hashId key.publicParam layer)
    (leaves hashId key.publicParam key.prf layer) LAYER_HEIGHT e

/-- Correctness: every signature that `sign` makes verifies under the key's public key. -/
theorem verify_sign (key : Key) (idx : LeafIndex) (msg : Message) {sig : Signature}
    (signed : sign key idx msg = some sig) : verify key.publicKey msg sig = true := by
  unfold sign at signed
  dsimp only at signed
  split at signed
  · cases signed
  rename_i rho y bottomSigned
  split at signed
  · cases signed
  rename_i rho' y' topSigned
  simp only [Option.some.injEq] at signed
  subst signed
  have bottom := layerRoot_otsSign key .bottom idx.toNat msg.toArray
    (by simpa using bottomSigned)
  have top := layerRoot_otsSign key .top (bottomTree idx) _ topSigned
  have below : bottomTree idx / 2 ^ LAYER_HEIGHT = 0 := by
    have := idx.toNat_lt
    simp only [bottomTree, LAYER_HEIGHT] at this ⊢
    omega
  rw [below] at top
  unfold verify verifyWith
  dsimp only [Key.publicKey]
  rw [Id.run_bind, show UInt32.toNat idx = idx.toNat from rfl, bottom]
  dsimp only
  rw [Id.run_bind, show UInt32.toNat idx / 2 ^ LAYER_HEIGHT = bottomTree idx from rfl, top]
  dsimp only
  rw [Id.run_pure]
  simp

end EthLib.Cryptography.Xmss.Signing

namespace EthLib.Consensus

open Base Cryptography Cryptography.Hash.Keccak Serialization.Ssz

/-! ## Bytes read back at their offset -/

/-- Two lanes read at the offset where their bytes sit in a buffer are those lanes. -/
theorem Lanes2.read_of_toList {b : ByteArray} {pre post : List UInt8} {w : Lanes2}
    (split : b.data.toList = pre ++ w.bytes.toList ++ post) : Lanes2.read b pre.length = w := by
  have size : pre.length + 16 ≤ b.size := by
    have := congrArg List.length split
    simp only [Array.length_toList, List.length_append, Vector.length_toList] at this
    simp only [ByteArray.size]
    omega
  apply Lanes2.bytes_injective
  rw [Lanes2.bytes_read b pre.length size]
  apply Vector.ext
  intro j hj
  rw [readBytes_eq_ofFn_data, Vector.getElem_ofFn, ← Array.getElem_toList]
  simp only [split, List.append_assoc]
  rw [List.getElem_append_right (by simp), List.getElem_append_left (by simpa using hj)]
  simp

/-- The bytes of a list of digests, in order. -/
def digestsBytes {n : Nat} (ds : Vector Xmss.Digest n) : List UInt8 :=
  ds.toList.flatMap (·.bytes.toList)

/-- Digests read at the offset where their bytes sit in a buffer are those digests. -/
theorem splitDigests_of_toList {b : ByteArray} {pre post : List UInt8} {n : Nat}
    {ds : Vector Xmss.Digest n} (split : b.data.toList = pre ++ digestsBytes ds ++ post) :
    Xmss.splitDigests n b pre.length = ds := by
  apply Vector.ext
  intro i hi
  simp only [Xmss.splitDigests, Vector.getElem_ofFn]
  have hi' : i < ds.toList.length := by simpa using hi
  have whole : ds.toList = ds.toList.take i ++ ds[i] :: ds.toList.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i ds.toList]
    rw [← List.getElem_cons_drop hi']
    simp
  have before : ((ds.toList.take i).flatMap (fun d : Xmss.Digest => d.bytes.toList)).length =
      16 * i := by
    rw [List.length_flatMap]
    simp only [Vector.length_toList, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_take]
    omega
  have at_i : b.data.toList = (pre ++ (ds.toList.take i).flatMap
      (fun d : Xmss.Digest => d.bytes.toList)) ++ ds[i].bytes.toList ++
      ((ds.toList.drop (i + 1)).flatMap (fun d : Xmss.Digest => d.bytes.toList) ++ post) := by
    rw [split, digestsBytes]
    conv_lhs => rw [whole]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have read := Lanes2.read_of_toList at_i
  rw [List.length_append, before] at read
  exact read

/-! ## The encodings read back -/

/-- The bytes of a list of digests, packed, are those digests' bytes in order. -/
theorem packDigests_toList {n : Nat} (ds : Vector Xmss.Digest n) :
    (Xmss.packDigests ds).data.toList = digestsBytes ds := by
  rcases ds with ⟨arr, rfl⟩
  simp [Xmss.packDigests, Base.packBytes, digestsBytes, Vector.flatten, Vector.map,
    Array.toList_flatten, List.flatMap, Function.comp_def]
  rfl

/-- The bytes of one layer's signature, in order. -/
def layerBytes (sig : Xmss.LayerSignature) : List UInt8 :=
  sig.randomizer.bytes.toList ++ digestsBytes sig.chainValues ++ digestsBytes sig.path

theorem length_digestsBytes {n : Nat} (ds : Vector Xmss.Digest n) :
    (digestsBytes ds).length = 16 * n := by
  rw [digestsBytes, List.length_flatMap]
  simp only [Vector.length_toList, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem length_layerBytes (sig : Xmss.LayerSignature) :
    (layerBytes sig).length = Xmss.Constants.LAYER_SIG_SIZE := by
  simp only [layerBytes, List.length_append, length_digestsBytes, Vector.length_toList]
  simp [Xmss.Constants.LAYER_SIG_SIZE,
    Xmss.Constants.RANDOMIZER_LEN, Xmss.Constants.V, Xmss.Constants.LAYER_HEIGHT,
    Xmss.Constants.DIGEST_LEN]

theorem encodeLayerSignature_toList (sig : Xmss.LayerSignature) :
    (Xmss.encodeLayerSignature sig).data.toList = layerBytes sig := by
  simp [Xmss.encodeLayerSignature, layerBytes, packDigests_toList, Base.packBytes]
  rfl

/-- One layer's signature read at the offset where its bytes sit in a buffer is that signature. -/
theorem decodeLayerSignature_of_toList {b : ByteArray} {pre post : List UInt8}
    {sig : Xmss.LayerSignature} (split : b.data.toList = pre ++ layerBytes sig ++ post)
    (h : pre.length + Xmss.Constants.LAYER_SIG_SIZE ≤ b.size) :
    Xmss.decodeLayerSignature b pre.length h = sig := by
  obtain ⟨randomizer, chainValues, path⟩ := sig
  simp only [layerBytes] at split
  simp only [Xmss.decodeLayerSignature, Xmss.LayerSignature.mk.injEq]
  refine ⟨Lanes2.read_of_toList (post := digestsBytes chainValues ++ digestsBytes path ++ post)
    (by rw [split]; simp only [List.append_assoc]), ?_, ?_⟩
  · have read := splitDigests_of_toList (pre := pre ++ randomizer.bytes.toList)
      (ds := chainValues) (post := digestsBytes path ++ post)
      (by rw [split]; simp only [List.append_assoc])
    have offset : (pre ++ randomizer.bytes.toList).length =
        pre.length + Xmss.Constants.RANDOMIZER_LEN := by
      simp only [List.length_append, Vector.length_toList]
      rfl
    rw [offset] at read
    exact read
  · have read := splitDigests_of_toList (pre := pre ++ randomizer.bytes.toList ++
      digestsBytes chainValues) (ds := path) (post := post)
      (by rw [split]; simp only [List.append_assoc])
    have offset : (pre ++ randomizer.bytes.toList ++ digestsBytes chainValues).length =
        pre.length + Xmss.Constants.RANDOMIZER_LEN +
          Xmss.Constants.V * Xmss.Constants.DIGEST_LEN := by
      simp only [List.length_append, Vector.length_toList, length_digestsBytes]
      rw [Nat.mul_comm 16]
      rfl
    rw [offset] at read
    exact read

/-- The bytes of a signature, in order: its leaf index, then its two layers. -/
def signatureBytes (sig : Xmss.Signature) : List UInt8 :=
  (ByteOrder.toLE Xmss.Constants.LEAF_INDEX_SIZE sig.leafIndex.toNat).toList ++
    layerBytes sig.bottom ++ layerBytes sig.top

theorem encodeSignature_toList (sig : Xmss.Signature) :
    (Xmss.encodeSignature sig).data.toList = signatureBytes sig := by
  simp only [Xmss.encodeSignature, signatureBytes, ByteArray.data_append, Array.toList_append,
    encodeLayerSignature_toList]
  rfl

theorem size_encodeSignature (sig : Xmss.Signature) :
    (Xmss.encodeSignature sig).size = Xmss.Constants.SIG_SIZE := by
  have := congrArg List.length (encodeSignature_toList sig)
  simp only [Array.length_toList, signatureBytes, List.length_append, Vector.length_toList,
    length_layerBytes] at this
  simp only [ByteArray.size, this, Xmss.Constants.SIG_SIZE]
  omega

/-- The bytes at the start of a buffer read as the prefix there. -/
private theorem readBytes_of_toList {b : ByteArray} {n : Nat} {v : Vector UInt8 n}
    {post : List UInt8} (split : b.data.toList = v.toList ++ post) (h : 0 + n ≤ b.size) :
    readBytes b 0 n h = v := by
  apply Vector.ext
  intro j hj
  rw [readBytes_eq_ofFn_data, Vector.getElem_ofFn, ← Array.getElem_toList]
  simp only [split, Nat.zero_add]
  rw [List.getElem_append_left (by simpa using hj)]
  simp

/-- An encoded signature decodes to itself. -/
theorem decodeSignature_encodeSignature (sig : Xmss.Signature) :
    Xmss.decodeSignature (Xmss.encodeSignature sig) = .ok sig := by
  have split := encodeSignature_toList sig
  unfold Xmss.decodeSignature
  rw [dite_eq_left (size_encodeSignature sig)]
  obtain ⟨leafIndex, bottom, top⟩ := sig
  simp only [signatureBytes] at split
  congr 1
  simp only [Xmss.Signature.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · unfold Xmss.decodeLeafIndex
    rw [readBytes_of_toList (v := ByteOrder.toLE Xmss.Constants.LEAF_INDEX_SIZE leafIndex.toNat)
      (post := layerBytes bottom ++ layerBytes top)
      (by rw [split]; simp only [List.append_assoc]), ByteOrder.ofLE_toLE]
    have lt : leafIndex.toNat < 256 ^ Xmss.Constants.LEAF_INDEX_SIZE := leafIndex.toNat_lt
    rw [Nat.mod_eq_of_lt lt]
    exact UInt32.ofNat_toNat
  · have := decodeLayerSignature_of_toList
      (pre := (ByteOrder.toLE Xmss.Constants.LEAF_INDEX_SIZE leafIndex.toNat).toList)
      (post := layerBytes top) (b := Xmss.encodeSignature ⟨leafIndex, bottom, top⟩)
      (sig := bottom) (by rw [split]) (by
        rw [size_encodeSignature, Vector.length_toList]
        decide)
    simpa [Xmss.Constants.LEAF_INDEX_SIZE] using this
  · have := decodeLayerSignature_of_toList
      (pre := (ByteOrder.toLE Xmss.Constants.LEAF_INDEX_SIZE leafIndex.toNat).toList ++
        layerBytes bottom) (post := [])
      (b := Xmss.encodeSignature ⟨leafIndex, bottom, top⟩)
      (sig := top) (by rw [split]; simp) (by
        simp only [List.length_append, Vector.length_toList, length_layerBytes,
          size_encodeSignature]
        decide)
    simpa [length_layerBytes, Xmss.Constants.LEAF_INDEX_SIZE] using this

theorem encodePublicKey_toList (pk : Xmss.PublicKey) :
    (Xmss.encodePublicKey pk).data.toList =
      pk.root.bytes.toList ++ pk.publicParam.bytes.toList := by
  simp [Xmss.encodePublicKey, Base.packBytes]
  rfl

theorem size_encodePublicKey (pk : Xmss.PublicKey) :
    (Xmss.encodePublicKey pk).size = Xmss.Constants.PUB_KEY_SIZE := by
  have := congrArg List.length (encodePublicKey_toList pk)
  simp only [Array.length_toList, List.length_append, Vector.length_toList] at this
  simp only [ByteArray.size, this]
  rfl

/-- An encoded public key decodes to itself. -/
theorem decodePublicKey_encodePublicKey (pk : Xmss.PublicKey) :
    Xmss.decodePublicKey (Xmss.encodePublicKey pk) = .ok pk := by
  have split := encodePublicKey_toList pk
  unfold Xmss.decodePublicKey
  rw [ite_eq_left (size_encodePublicKey pk)]
  obtain ⟨root, publicParam⟩ := pk
  congr 1
  simp only [Xmss.PublicKey.mk.injEq]
  refine ⟨Lanes2.read_of_toList (pre := []) (post := publicParam.bytes.toList)
    (by rw [split]; rfl), ?_⟩
  have := Lanes2.read_of_toList (pre := root.bytes.toList) (post := []) (w := publicParam)
    (b := Xmss.encodePublicKey ⟨root, publicParam⟩) (by rw [split]; simp)
  simp only [Vector.length_toList] at this
  exact this

/-! ## Keys and signatures as the bytes of the chain -/

/-- The 32 bytes of a leanXMSS public key, as a registration holds them. -/
def publicKeyBytes (pk : Xmss.PublicKey) : XMSSPubkey :=
  ⟨(Xmss.encodePublicKey pk).data, size_encodePublicKey pk⟩

/-- The 2404 bytes of a leanXMSS signature, as a single attestation carries them. -/
def signatureVector (sig : Xmss.Signature) : XMSSSignature :=
  ⟨(Xmss.encodeSignature sig).data, size_encodeSignature sig⟩

/-- The message that the verifier of the chain checks for a 32-byte root. -/
def xmssMessage (root : Bytes32) : Xmss.Message :=
  Lanes4.read (packBytes root) 0

/-- The byte verifier of the transition on encoded keys and signatures is the scheme verifier. -/
theorem leanXmssVerify_encode (pk : Xmss.PublicKey) (root : Bytes32) (sig : Xmss.Signature) :
    leanXmssVerify (publicKeyBytes pk) root (signatureVector sig) =
      Xmss.verify pk (xmssMessage root) sig := by
  unfold leanXmssVerify
  have pkBytes : packBytes (publicKeyBytes pk) = Xmss.encodePublicKey pk := rfl
  have sigBytes : packBytes (signatureVector sig) = Xmss.encodeSignature sig := rfl
  rw [pkBytes, sigBytes, decodePublicKey_encodePublicKey, decodeSignature_encodeSignature]
  rfl

/-! ## The signer and its contract -/

/-- A leanXMSS signer over some key material.

Each key has a public key, and may sign a message at a leaf index of its one-time keys. -/
structure XmssSigner (Key : Type) where
  /-- The public key of a key. -/
  publicKey : Key → Xmss.PublicKey
  /-- The signature of a message by a key at a leaf index, if it makes one. -/
  sign : Key → Xmss.LeafIndex → Xmss.Message → Option Xmss.Signature

/-- The correctness contract of a signer: every signature it makes verifies under its key.

It speaks of the scheme verifier `Cryptography.Xmss.verify`, not of the checks of a state. -/
def XmssSigner.Correct {Key : Type} (signer : XmssSigner Key) : Prop :=
  ∀ key leaf msg sig, signer.sign key leaf msg = some sig →
    Xmss.verify (signer.publicKey key) msg sig = true

/-- The leanXMSS signer of the scheme: `Sign(sk, idx, m)` with Keccak-256. -/
def leanXmssSigner : XmssSigner Xmss.Signing.Key where
  publicKey := Xmss.Signing.Key.publicKey
  sign := Xmss.Signing.sign

/-- The leanXMSS signer is correct. -/
theorem leanXmssSigner_correct : leanXmssSigner.Correct :=
  fun key leaf msg _ signed => Xmss.Signing.verify_sign key leaf msg signed

/-! ## The canonical single attestation of a duty -/

variable {preset : Preset}

/-- From PQ: the signature of attestation data by a key, at a leaf, in its target epoch.

It is the leanXMSS signature of the signing root of the data under the attester domain.

It is none when the signer makes no signature. -/
def getPqAttestationSignature {Key : Type} (config : Config) (state : BeaconState preset .pq)
    (signer : XmssSigner Key) (key : Key) (leaf : Xmss.LeafIndex) (data : AttestationData) :
    Except ValidatorDutyError (Option XMSSSignature) := do
  -- The attester domain at the target epoch, from the state.
  let domain ← (getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)).mapError
    .accessor
  -- The signing root of the data under that domain.
  let root ← (computeSigningRoot data domain).mapError .ssz
  -- Its leanXMSS signature, read as the verifier reads the root, and encoded.
  return (signer.sign key leaf (xmssMessage root)).map signatureVector

/-- From PQ: the single attestation of a duty, signed by the attester's key at a leaf.

It is none when the signer makes no signature. -/
def constructPqSingleAttestation {Key : Type} (config : Config) (state : BeaconState preset .pq)
    (signer : XmssSigner Key) (key : Key) (leaf : Xmss.LeafIndex) (data : AttestationData)
    (committeeIndex : CommitteeIndex) (validatorIndex : ValidatorIndex) :
    Except ValidatorDutyError (Option SingleAttestationPq) := do
  let signature ← getPqAttestationSignature config state signer key leaf data
  return signature.map fun signature =>
    { committeeIndex, attesterIndex := validatorIndex, data, signature }

/-- The canonical single attestation of a duty reads a domain and a signing root.

Both always have values.

It is built exactly when the signer signs the root. -/
theorem constructPqSingleAttestation_eq {Key : Type} (config : Config)
    (state : BeaconState preset .pq) (signer : XmssSigner Key) (key : Key)
    (leaf : Xmss.LeafIndex) (data : AttestationData) (committeeIndex : CommitteeIndex)
    (validatorIndex : ValidatorIndex) :
    ∃ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧
      constructPqSingleAttestation config state signer key leaf data committeeIndex
        validatorIndex = .ok ((signer.sign key leaf (xmssMessage root)).map fun sig =>
          ⟨committeeIndex, validatorIndex, data, signatureVector sig⟩) := by
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ := computeSigningRoot_total data (SszType.AlwaysSized.sized _) domain
  refine ⟨domain, root, domained, rooted, ?_⟩
  simp only [constructPqSingleAttestation, getPqAttestationSignature, domained, rooted,
    Except.mapError, bind, Except.bind, pure, Except.pure, Option.map_map]
  rfl

/-- A built canonical single has the duty, and a signature of the signing root of its data. -/
theorem constructPqSingleAttestation_spec {Key : Type} {config : Config}
    {state : BeaconState preset .pq} {signer : XmssSigner Key} {key : Key}
    {leaf : Xmss.LeafIndex} {data : AttestationData} {committeeIndex : CommitteeIndex}
    {validatorIndex : ValidatorIndex} {single : SingleAttestationPq}
    (built : constructPqSingleAttestation config state signer key leaf data committeeIndex
      validatorIndex = .ok (some single)) :
    single.committeeIndex = committeeIndex ∧ single.attesterIndex = validatorIndex ∧
      single.data = data ∧ ∃ domain root sig,
        getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
        computeSigningRoot data domain = .ok root ∧
        signer.sign key leaf (xmssMessage root) = some sig ∧
        single.signature = signatureVector sig := by
  obtain ⟨domain, root, domained, rooted, computed⟩ :=
    constructPqSingleAttestation_eq config state signer key leaf data committeeIndex
      validatorIndex
  rw [computed, Except.ok.injEq] at built
  cases signed : signer.sign key leaf (xmssMessage root) with
  | none => simp [signed] at built
  | some sig =>
    simp only [signed, Option.map_some, Option.some.injEq] at built
    subst built
    exact ⟨rfl, rfl, rfl, domain, root, sig, domained, rooted, signed, rfl⟩

/-- The canonical single of a duty carries a signature that the chain accepts.

The signer must be correct, and the first registration of the attester must hold its public key.

The checks must verify leanXMSS as the chain does. -/
theorem signed_constructPqSingleAttestation {Key : Type} {config : Config}
    {checks : SignatureChecks} (leanXmss : checks.xmssVerify = leanXmssVerify)
    {state : BeaconState preset .pq} {signer : XmssSigner Key} (correct : signer.Correct)
    {key : Key} {leaf : Xmss.LeafIndex} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {validatorIndex : ValidatorIndex}
    {single : SingleAttestationPq}
    (built : constructPqSingleAttestation config state signer key leaf data committeeIndex
      validatorIndex = .ok (some single))
    {registration : ValidatorPQRegistration}
    (registered : (state.validatorPqRegistrations (by decide)).data.find?
      (·.validatorIndex == validatorIndex) = some registration)
    (owned : pqKey registration.pqData = publicKeyBytes (signer.publicKey key)) :
    ∃ registration,
      (state.validatorPqRegistrations (by decide)).data.find?
        (·.validatorIndex == single.attesterIndex) = some registration ∧
      ∃ domain root,
        getDomain config state DOMAIN_BEACON_ATTESTER (some single.data.target.epoch) =
          .ok domain ∧
        computeSigningRoot single.data domain = .ok root ∧
        checks.xmssVerify (pqKey registration.pqData) root single.signature = true := by
  obtain ⟨-, attester, sameData, domain, root, sig, domained, rooted, signed, signature⟩ :=
    constructPqSingleAttestation_spec built
  refine ⟨registration, attester ▸ registered, domain, root, sameData ▸ domained,
    sameData ▸ rooted, ?_⟩
  rw [leanXmss, owned, signature, leanXmssVerify_encode]
  exact correct key leaf _ sig signed

/-- The canonical single of a duty is a signed duty.

The attester holds a seat at the committee position, which is below the count of its slot. -/
theorem pqSignedDuty_constructPqSingleAttestation {Key : Type} {config : Config}
    {checks : SignatureChecks} (leanXmss : checks.xmssVerify = leanXmssVerify)
    {state : BeaconState preset .pq} {signer : XmssSigner Key} (correct : signer.Correct)
    {key : Key} {leaf : Xmss.LeafIndex} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {validatorIndex : ValidatorIndex}
    {single : SingleAttestationPq}
    (built : constructPqSingleAttestation config state signer key leaf data committeeIndex
      validatorIndex = .ok (some single))
    {registration : ValidatorPQRegistration}
    (registered : (state.validatorPqRegistrations (by decide)).data.find?
      (·.validatorIndex == validatorIndex) = some registration)
    (owned : pqKey registration.pqData = publicKeyBytes (signer.publicKey key))
    (inRange : committeeIndex < getCommitteeCountPerSlot state
      (computeEpochAtSlot preset data.slot))
    (seated : ∃ committee, getBeaconCommittee state data.slot committeeIndex = .ok committee ∧
      validatorIndex ∈ committee) :
    PqSignedDuty config checks state single := by
  obtain ⟨index, attester, sameData, -⟩ := constructPqSingleAttestation_spec built
  subst index attester sameData
  exact ⟨inRange, seated,
    signed_constructPqSingleAttestation leanXmss correct built registered owned,
    SszType.hashTreeRoot_total (SszType.AlwaysSized.sized _)⟩

/-- With the leanXMSS signer and the checks of the chain, the canonical single is a signed duty.
-/
theorem pqSignedDuty_leanXmss {config : Config} {state : BeaconState preset .pq}
    {key : Xmss.Signing.Key} {leaf : Xmss.LeafIndex} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {validatorIndex : ValidatorIndex}
    {single : SingleAttestationPq}
    (built : constructPqSingleAttestation config state leanXmssSigner key leaf data
      committeeIndex validatorIndex = .ok (some single))
    {registration : ValidatorPQRegistration}
    (registered : (state.validatorPqRegistrations (by decide)).data.find?
      (·.validatorIndex == validatorIndex) = some registration)
    (owned : pqKey registration.pqData = publicKeyBytes key.publicKey)
    (inRange : committeeIndex < getCommitteeCountPerSlot state
      (computeEpochAtSlot preset data.slot))
    (seated : ∃ committee, getBeaconCommittee state data.slot committeeIndex = .ok committee ∧
      validatorIndex ∈ committee) :
    PqSignedDuty config .bls state single :=
  pqSignedDuty_constructPqSingleAttestation rfl leanXmssSigner_correct built registered owned
    inRange seated

end EthLib.Consensus
