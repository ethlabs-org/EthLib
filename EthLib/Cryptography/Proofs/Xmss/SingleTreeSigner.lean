module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.Bytes
public import EthLib.Cryptography.Xmss.SingleTree
public import EthLib.Cryptography.Proofs.Merkle.Completeness
public import EthLib.Cryptography.Proofs.Xmss.Ots

/-!
# Single-tree leanXMSS signer

Source: leanXMSS, Details steps 1, 3, 5, 6, 7 and 9.

The model covers the full key range.

It does not track spent leaves; the caller must never reuse a leaf.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.SingleTree

open Base Base.ByteOrder

/-- The seed of a full-range key. -/
abbrev SecretKey := Vector UInt8 32

/-- The full range and the keys address separate these bytes from every other SHAKE use. -/
def keyMaterial (seed : SecretKey) : Vector UInt8 50 :=
  Hash.Keccak.shake256 ("leanXMSS".toUTF8 ++ ByteArray.mk #[0, 0]
    ++ packBytes (toBE 4 0) ++ packBytes (toBE 4 (2 ^ 32 - 1))
    ++ address 9 0 0 0 ++ packBytes seed) 50

/-- The first 18 bytes of the key derivation are public. -/
def publicParam (seed : SecretKey) : Digest :=
  Vector.ofFn fun i => (keyMaterial seed)[i.val]'(Nat.lt_trans i.isLt (by decide))

/-- A single SHAKE call produces all 72 chain starts in order. -/
def chainStarts (seed : SecretKey) (param : Digest) (e : UInt32) : Vector Digest 72 :=
  let bytes := Hash.Keccak.shake256 (packBytes param ++ address 5 e 0 0 ++ packBytes seed)
    (72 * 18)
  Vector.ofFn fun i => Vector.ofFn fun j =>
    bytes[18 * i.val + j.val]'(by have := i.isLt; have := j.isLt; omega)

/-- The one-time public key is the leaf at index `j`. -/
def leafAt (seed : SecretKey) (param : Digest) (j : Nat) : Id Digest := do
  let e := UInt32.ofNat j
  let starts := chainStarts seed param e
  let ends ← HashSig.ofFnInOrder 72 fun i => chain digest param e i 0 3 (by decide) starts[i]
  leafHash digest param e ends

/-- Build the full key's height-32 public tree. -/
def keyGen (seed : SecretKey) : PublicKey :=
  let param := publicParam seed
  ⟨(Merkle.root (nodeHash digest param) (leafAt seed param) 32).run, param⟩

/-- The last 32 bytes of the key derivation supply the private randomizer key. -/
def randomizerBase (seed : SecretKey) (param : Digest) (e : UInt32) (msg : Message) : Digest :=
  let material := keyMaterial seed
  let skPrf : Vector UInt8 32 := Vector.ofFn fun i =>
    material[18 + i.val]'(by have := i.isLt; omega)
  digest (packBytes skPrf ++ packBytes param ++ frameMessage msg ++ packBytes (toBE 4 e.toNat))

/-- The trial counter adds to the randomizer as a big-endian integer modulo `2^144`. -/
def trialRandomizer (base : Digest) (counter : Nat) : Digest :=
  toBE 18 (ofBE base.toList + counter)

/-- Search for a codeword under the key and sign it at leaf `e`. -/
def sign (seed : SecretKey) (e : UInt32) (msg : Message) : Option Signature := Id.run do
  let key := keyGen seed
  let base := randomizerBase seed key.publicParam e msg
  let some (randomizer, x) ← Wots.findFirst (trialRandomizer base)
    (fun r => codeword? <$> messageDigest digest key e msg r) 0 (2 ^ 32)
    | return none
  let starts := chainStarts seed key.publicParam e
  let sig ← HashSig.ofFnInOrder 72 fun i =>
    chain digest key.publicParam e i 0 x[i].val (by have := x[i].isLt; omega) starts[i]
  let path ← Merkle.path (nodeHash digest key.publicParam) (leafAt seed key.publicParam)
    32 e.toNat
  return some ⟨e, randomizer, sig, path⟩

local notation "walk" => (chain (m := Id) digest)

/-- Revealing one chain position and completing its walk reaches the same chain end. -/
private theorem chain_reveal_end (param : Digest) (e : UInt32) (i : ChainIndex)
    (x : Digit) (start : Digest) :
    (walk param e i x.val (3 - x.val) (by have := x.isLt; omega)
      (walk param e i 0 x.val (by have := x.isLt; omega) start).run).run =
    (walk param e i 0 3 (by decide) start).run := by
  have := x.isLt
  unfold chain
  rw [← Wots.chain_add_at (chainStep (m := Id) digest param e i) 0 x.val (3 - x.val)
    x.val (by omega) (by omega) (by omega)]
  exact congrArg Id.run (Wots.chain_steps_congr _ _ (by omega) _ _ _)

/-- Every signature returned by the full-range signer verifies under its public key. -/
theorem verify_sign (seed : SecretKey) (e : UInt32) (msg : Message) {sig : Signature}
    (signed : sign seed e msg = some sig) : verify (keyGen seed) msg sig = true := by
  unfold sign at signed
  simp only [Id.run_bind] at signed
  generalize found : (Wots.findFirst (m := Id)
    (trialRandomizer (randomizerBase seed (keyGen seed).publicParam e msg))
    (fun r => codeword? <$> messageDigest (m := Id) digest (keyGen seed) e msg r)
    0 (2 ^ 32)).run
    = result at signed
  rcases result with _ | ⟨randomizer, x⟩
  · simp at signed
  simp only [Id.run_bind, Id.run_pure, Option.some.injEq] at signed
  subst sig
  -- The search only returns a randomizer whose digest gives the displayed digits.
  have tested := Wots.findFirst_some _ _ _ _ found
  rw [Id.run_map] at tested
  unfold verify verifyWith
  simp only [Id.run_bind, tested, Id.run_pure]
  -- Pointwise completion gives exactly the leaf's full chains.
  have ends : (HashSig.ofFnInOrder (m := Id) 72 fun i =>
      walk (keyGen seed).publicParam e i x[i] (3 - x[i].val)
        (by have := x[i].isLt; omega) (HashSig.ofFnInOrder (m := Id) 72 fun j =>
          walk (keyGen seed).publicParam e j 0 x[j].val
            (by have := x[j].isLt; omega)
            (chainStarts seed (keyGen seed).publicParam e)[j]).run[i]).run =
    (HashSig.ofFnInOrder (m := Id) 72 fun i => walk (keyGen seed).publicParam e i 0 3
      (by decide) (chainStarts seed (keyGen seed).publicParam e)[i]).run := by
    apply Vector.ext
    intro i hi
    rw [HashSig.getElem_ofFnInOrder, HashSig.getElem_ofFnInOrder]
    simp only [Fin.getElem_fin, HashSig.getElem_ofFnInOrder]
    exact chain_reveal_end _ _ _ _ _
  rw [ends]
  -- The siblings of this recovered leaf climb to the same full tree root.
  have leaf : (leafHash (m := Id) digest (keyGen seed).publicParam e
      (HashSig.ofFnInOrder (m := Id) 72 fun i => walk (keyGen seed).publicParam e i 0 3
        (by decide) (chainStarts seed (keyGen seed).publicParam e)[i]).run).run =
      (leafAt seed (keyGen seed).publicParam e.toNat).run := by
    simp [leafAt]
  rw [leaf, Merkle.climb_path_root _ _ e.toNat_lt]
  exact decide_eq_true rfl

/-- The signer records the selected leaf in every signature it produces. -/
theorem sign_leafIndex (seed : SecretKey) (e : UInt32) (msg : Message) {sig : Signature}
    (signed : sign seed e msg = some sig) : sig.leafIndex = e := by
  unfold sign at signed
  simp only [Id.run_bind] at signed
  split at signed
  · simp only [Id.run_bind, Id.run_pure, Option.some.injEq] at signed
    exact congrArg Signature.leafIndex signed.symm
  · simp at signed

@[simp] theorem size_encodeSignature (sig : Signature) : (encodeSignature sig).size = 1894 := by
  simp [encodeSignature]

/-- Reading a public key returns the key that was written. -/
theorem decodePublicKey_encodePublicKey (key : PublicKey) :
    decodePublicKey (encodePublicKey key) = some key := by
  unfold decodePublicKey
  rw [dite_eq_left_of_eq_true (eq_true (by simp [encodePublicKey]))]
  apply congrArg some
  change PublicKey.mk _ _ = PublicKey.mk key.root key.publicParam
  simp only [PublicKey.mk.injEq]
  constructor
  · apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn, Nat.zero_add, encodePublicKey]
    rw [ByteArray.getElem_append_left (by simpa using hi)]
    rfl
  · apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn, encodePublicKey]
    rw [ByteArray.getElem_append_right (by simp)]
    simp [packBytes, Nat.add_comm 18 i]

/-- Reading a signature returns the signature that was written. -/
theorem decodeSignature_encodeSignature (sig : Signature) :
    decodeSignature (encodeSignature sig) = some sig := by
  unfold decodeSignature
  rw [dite_eq_left_of_eq_true (eq_true (size_encodeSignature sig))]
  apply congrArg some
  change Signature.mk _ _ _ _ = Signature.mk sig.leafIndex sig.randomizer sig.chainValues sig.path
  simp only [Signature.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have index : readBytes (encodeSignature sig) 0 4 (by simp) =
        toLE 4 sig.leafIndex.toNat := by
      apply Vector.ext
      intro i hi
      simp only [readBytes, Vector.getElem_ofFn, Nat.zero_add, encodeSignature]
      rw [ByteArray.getElem_append_left (by simp; omega),
        ByteArray.getElem_append_left (by simp; omega),
        ByteArray.getElem_append_left (by simpa using hi)]
      rfl
    rw [index, ofLE_toLE, Nat.mod_eq_of_lt sig.leafIndex.toNat_lt, UInt32.ofNat_toNat]
  · apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn, encodeSignature]
    rw [ByteArray.getElem_append_left (by simp; omega),
      ByteArray.getElem_append_left (by simp; omega),
      ByteArray.getElem_append_right (by simp)]
    simp [packBytes, Nat.add_comm 4 i]
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp only [readBytes, Vector.getElem_ofFn, encodeSignature]
    rw [ByteArray.getElem_append_left (by simp; omega),
      ByteArray.getElem_append_right (by simp; omega)]
    simp only [ByteArray.size_append, size_packBytes]
    change sig.chainValues.flatten[22 + 18 * i + j - (4 + 18)]'(by omega) =
      sig.chainValues[i][j]
    rw [Vector.getElem_flatten]
    have row : (22 + 18 * i + j - (4 + 18)) / 18 = i := by omega
    have col : (22 + 18 * i + j - (4 + 18)) % 18 = j := by omega
    simp only [row, col]
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp only [readBytes, Vector.getElem_ofFn, encodeSignature]
    rw [ByteArray.getElem_append_right (by simp; omega)]
    simp only [ByteArray.size_append, size_packBytes]
    change sig.path.flatten[1318 + 18 * i + j - (4 + 18 + 72 * 18)]'(by omega) =
      sig.path[i][j]
    rw [Vector.getElem_flatten]
    have row : (1318 + 18 * i + j - (4 + 18 + 72 * 18)) / 18 = i := by omega
    have col : (1318 + 18 * i + j - (4 + 18 + 72 * 18)) % 18 = j := by omega
    simp only [row, col]

end EthLib.Cryptography.Xmss.SingleTree
