module

public import EthLib.Cryptography.Xmss.Serialization
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes

/-!
# Proofs: leanXMSS keys and signatures decode to what was encoded

`decodePublicKey` inverts `encodePublicKey`, and `decodeSignature` inverts `encodeSignature`.

So a verifier that reads the bytes of an honest key and signature reads that key and signature.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open EthLib.Base EthLib.Cryptography.Hash.Keccak EthLib.Cryptography.Hash.Keccak.Internal
  EthLib.Cryptography.Xmss.Constants

/-! ## Lanes read from their bytes -/

/-- A lane read where a buffer holds the lane's bytes is that lane. -/
theorem laneAt_of_bytes (bytes : ByteArray) (s : Nat) (v : UInt64)
    (held : ∀ k < 8, byteAtOrZero bytes (s + k) = (bytesOfLane v).getD k 0) :
    Internal.laneAt bytes s = v := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Internal.laneAt_testBit _ _ _ hi, held (i / 8) (by omega),
    testBit_getD_bytesOfLane _ _ _ (by omega) (by omega), testBit_toNat_lane]
  congr 1
  omega

/-- Two lanes read where a buffer holds their bytes are those lanes. -/
theorem Lanes2.read_of_bytes (bytes : ByteArray) (s : Nat) (w : Lanes2)
    (held : ∀ j (h : j < 16), byteAtOrZero bytes (s + j) = w.bytes[j]) :
    Lanes2.read bytes s = w := by
  apply Lanes2.ext
  · apply laneAt_of_bytes
    intro k hk
    rw [held k (by omega), getElem_lanes2_bytes _ _ (by omega)]
    simp [hk, Nat.mod_eq_of_lt hk]
  · apply laneAt_of_bytes
    intro k hk
    rw [Nat.add_assoc, held (8 + k) (by omega), getElem_lanes2_bytes _ _ (by omega)]
    simp [show ¬ 8 + k < 8 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hk]

/-! ## Bytes held at an offset -/

/-- A buffer holds bytes `v` at offset `s`: its bytes from `s` on are those of `v`. -/
def Holds (bytes : ByteArray) (s : Nat) (v : ByteArray) : Prop :=
  ∀ j < v.size, byteAtOrZero bytes (s + j) = byteAtOrZero v j

theorem Holds.refl (v : ByteArray) : Holds v 0 v := fun j _ => by rw [Nat.zero_add]

/-- Bytes held inside the first part of a join are held in the join. -/
theorem Holds.append_left {a v : ByteArray} {s : Nat} (held : Holds a s v)
    (fits : s + v.size ≤ a.size) (b : ByteArray) : Holds (a ++ b) s v := fun j hj => by
  rw [byteAtOrZero_append, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  exact held j hj

/-- Bytes held in the second part of a join are held in the join, past the first part. -/
theorem Holds.append_right {b v : ByteArray} {s : Nat} (held : Holds b s v) (a : ByteArray) :
    Holds (a ++ b) (a.size + s) v := fun j hj => by
  rw [byteAtOrZero_append, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    show a.size + s + j - a.size = s + j by omega]
  exact held j hj

/-- A buffer that holds a join holds its first part. -/
theorem Holds.left {bytes u w : ByteArray} {s : Nat} (held : Holds bytes s (u ++ w)) :
    Holds bytes s u := fun j hj => by
  have := held j (by rw [ByteArray.size_append]; omega)
  rwa [byteAtOrZero_append, ite_eq_left_of_eq_true _ _ (eq_true hj)] at this

/-- A buffer that holds a join holds its second part, past the first. -/
theorem Holds.right {bytes u w : ByteArray} {s : Nat} (held : Holds bytes s (u ++ w)) :
    Holds bytes (s + u.size) w := fun j hj => by
  have := held (u.size + j) (by rw [ByteArray.size_append]; omega)
  rwa [byteAtOrZero_append, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    show u.size + j - u.size = j by omega,
    ← Nat.add_assoc] at this

/-- Two lanes read where a buffer holds their bytes are those lanes. -/
theorem Lanes2.read_of_holds {bytes : ByteArray} {s : Nat} {w : Lanes2}
    (held : Holds bytes s (bytesOfVector w.bytes)) : Lanes2.read bytes s = w :=
  Lanes2.read_of_bytes bytes s w fun j hj => by
    rw [held j (by simpa using hj), byteAtOrZero_bytesOfVector _ hj]

/-- Digests split where a buffer holds their bytes are those digests. -/
theorem splitDigests_of_holds {bytes : ByteArray} {s n : Nat} {ds : Vector Digest n}
    (held : Holds bytes s (packDigests ds)) : splitDigests n bytes s = ds := by
  apply Vector.ext
  intro i hi
  simp only [splitDigests, Vector.getElem_ofFn]
  apply Lanes2.read_of_bytes
  intro j hj
  have := held (16 * i + j) (by simp [packDigests]; omega)
  rw [← Nat.add_assoc] at this
  rw [this, packDigests, byteAtOrZero_bytesOfVector _ (by omega), Vector.getElem_flatten,
    Vector.getElem_map]
  have row : (16 * i + j) / 16 = i := by omega
  have column : (16 * i + j) % 16 = j := by omega
  simp only [row, column]

/-! ## Keys and signatures -/

/-- A public key decodes to the key that was encoded. -/
theorem decodePublicKey_encodePublicKey (pk : PublicKey) :
    decodePublicKey (encodePublicKey pk) = .ok pk := by
  have held := Holds.refl (encodePublicKey pk)
  unfold encodePublicKey at held
  have size :
      (bytesOfVector pk.root.bytes ++ bytesOfVector pk.publicParam.bytes).size = PUB_KEY_SIZE := by
    simp [PUB_KEY_SIZE, DIGEST_LEN, PUBLIC_PARAM_LEN]
  unfold decodePublicKey encodePublicKey
  rw [ite_eq_left_of_eq_true _ _ (eq_true size)]
  congr 1
  have root := Lanes2.read_of_holds held.left
  have param := Lanes2.read_of_holds held.right
  simp only [size_bytesOfVector, Nat.zero_add] at param
  rw [root, show DIGEST_LEN = 16 from rfl, param]

/-- The bytes of one layer's signature. -/
private theorem size_encodeLayerSignature (sig : LayerSignature) :
    (encodeLayerSignature sig).size = LAYER_SIG_SIZE := by
  simp [encodeLayerSignature, packDigests, LAYER_SIG_SIZE, RANDOMIZER_LEN, DIGEST_LEN, V,
    LAYER_HEIGHT]

/-- A layer's signature reads back where a buffer holds its bytes. -/
private theorem decodeLayerSignature_of_holds {bytes : ByteArray} {s : Nat}
    {sig : LayerSignature} (held : Holds bytes s (encodeLayerSignature sig))
    (h : s + LAYER_SIG_SIZE ≤ bytes.size) :
    decodeLayerSignature bytes s h = sig := by
  unfold encodeLayerSignature at held
  have randomizer := Lanes2.read_of_holds held.left.left
  have chains := splitDigests_of_holds held.left.right
  have path := splitDigests_of_holds held.right
  simp only [ByteArray.size_append, size_bytesOfVector, ← Nat.add_assoc] at chains path
  unfold decodeLayerSignature
  rw [randomizer, show RANDOMIZER_LEN = 16 from rfl, chains]
  rw [show s + 16 + V * DIGEST_LEN = s + 16 + (packDigests sig.chainValues).size by
    simp [packDigests, DIGEST_LEN], path]

/-- A signature decodes to the signature that was encoded. -/
theorem decodeSignature_encodeSignature (sig : Signature) :
    decodeSignature (encodeSignature sig) = .ok sig := by
  have held := Holds.refl (encodeSignature sig)
  have size : (encodeSignature sig).size = SIG_SIZE := by
    simp [encodeSignature, size_encodeLayerSignature, SIG_SIZE, LEAF_INDEX_SIZE]
    omega
  unfold decodeSignature
  rw [dite_eq_left_of_eq_true (eq_true size)]
  congr 1
  unfold encodeSignature at held
  have bottom := decodeLayerSignature_of_holds held.left.right
    (by simp [size_encodeLayerSignature, LEAF_INDEX_SIZE])
  have top := decodeLayerSignature_of_holds held.right
    (by simp [size_encodeLayerSignature, LEAF_INDEX_SIZE])
  simp only [ByteArray.size_append, size_bytesOfVector, size_encodeLayerSignature] at bottom top
  -- The leaf index is the 4 little-endian bytes it was written as.
  have index : decodeLeafIndex (encodeSignature sig)
      (by rw [size]; simp [SIG_SIZE, LEAF_INDEX_SIZE]) = sig.leafIndex := by
    unfold decodeLeafIndex
    have read : readBytes (encodeSignature sig) 0 LEAF_INDEX_SIZE
        (by rw [size]; simp [SIG_SIZE, LEAF_INDEX_SIZE]) =
        ByteOrder.toLE LEAF_INDEX_SIZE sig.leafIndex.toNat := by
      apply Vector.ext
      intro i hi
      simp only [readBytes, Vector.getElem_ofFn, Nat.zero_add, encodeSignature]
      rw [ByteArray.getElem_append_left (by simp; omega),
        ByteArray.getElem_append_left (by simp; omega)]
      rfl
    rw [read, ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt (by
      have := sig.leafIndex.toNat_lt; simpa [LEAF_INDEX_SIZE] using this), UInt32.ofNat_toNat]
  rcases sig with ⟨leafIndex, b, t⟩
  simp only [Signature.mk.injEq]
  exact ⟨index, bottom, top⟩

end EthLib.Cryptography.Xmss
