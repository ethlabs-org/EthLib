module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.Bytes
public import EthLib.Cryptography.Xmss.SingleTreeSign
public import EthLib.Cryptography.Proofs.Merkle.Completeness
public import EthLib.Cryptography.Proofs.Merkle.Position
public import EthLib.Cryptography.Proofs.Xmss.Ots

/-!
# Proofs: a single-tree leanXMSS signature verifies

A signature that `SingleTree.sign` makes verifies under the key's `publicKey`.

It holds for a key over any range of leaves, the specification's key over every leaf included.

Every node above a leaf of the range is real.

So a leaf and its path climb to the root of the key's tree.

The signer does not track spent leaves; the caller must never reuse a leaf.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.SingleTree

open Base Base.ByteOrder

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

/-- A leaf index in the range is covered on level 0. -/
theorem covers_zero_of_contains {leaves : KeyLeaves} {e : Nat} (inside : leaves.contains e = true) :
    leaves.covers 0 e := by
  simpa [KeyLeaves.contains, KeyLeaves.covers] using inside

/-- The node above a covered leaf, `k` levels up, is covered. -/
theorem covers_ancestor {leaves : KeyLeaves} {e : Nat} (inside : leaves.covers 0 e) (k : Nat) :
    leaves.covers k (e / 2 ^ k) := by
  simp only [KeyLeaves.covers, Nat.pow_zero, Nat.div_one] at inside ⊢
  exact ⟨Nat.div_le_div_right inside.1, Nat.div_le_div_right inside.2⟩

/-- A covered node on level 0 is the leaf of its one-time key. -/
theorem node_zero_of_covers {publicParam : Digest} {seed : Seed} {leaves : KeyLeaves} {j : Nat}
    (covered : leaves.covers 0 j) :
    node publicParam seed leaves 0 j = oneTimeLeaf publicParam seed (UInt32.ofNat j) := by
  simp only [node, covered, ↓reduceIte]

/-- A covered node above level 0 is the hash of its two children. -/
theorem node_succ_of_covers {publicParam : Digest} {seed : Seed} {leaves : KeyLeaves}
    {level j : Nat} (covered : leaves.covers (level + 1) j) :
    node publicParam seed leaves (level + 1) j =
      (nodeHash (m := Id) digest publicParam ⟨level + 1, j⟩
        (node publicParam seed leaves level (2 * j))
        (node publicParam seed leaves level (2 * j + 1))).run := by
  simp only [node, covered, ↓reduceIte]

/-- Climbing `z` levels from a covered leaf with its path reaches the node `z` levels above it. -/
private theorem climb_take {publicParam : Digest} {seed : Seed} {leaves : KeyLeaves} {e : UInt32}
    (inside : leaves.covers 0 e.toNat) : ∀ z, z ≤ 32 →
      (Merkle.climb (nodeHash (m := Id) digest publicParam) ⟨0, e.toNat⟩
        (oneTimeLeaf publicParam seed e)
        ((path publicParam seed leaves e.toNat).toList.take z)).run =
      node publicParam seed leaves z (e.toNat / 2 ^ z)
  | 0, _ => by
    rw [List.take_zero, Merkle.climb_nil]
    simp only [Nat.pow_zero, Nat.div_one]
    rw [node_zero_of_covers (by simpa using inside), UInt32.ofNat_toNat]
  | z + 1, bound => by
    have ih := climb_take (publicParam := publicParam) (seed := seed) inside z (by omega)
    rw [Merkle.climb_take_succ _ _ _ _ z (by simp; omega), Id.run_bind, ih]
    -- The position `z` levels above the leaf, the node it holds and its sibling on the path.
    have above : (Merkle.Position.mk 0 e.toNat).ancestor z = ⟨z, e.toNat / 2 ^ z⟩ := by
      ext <;> simp
    have sibling : (path publicParam seed leaves e.toNat).toList[z]'(by simp; omega) =
        node publicParam seed leaves z (e.toNat / 2 ^ z ^^^ 1) := by
      simp [path]
    rw [above, sibling]
    -- The parent of that position is covered, so it is the hash of its children.
    have halve : e.toNat / 2 ^ (z + 1) = e.toNat / 2 ^ z / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [halve, node_succ_of_covers (halve ▸ covers_ancestor inside (z + 1))]
    -- The node and its sibling, in order, are the children of the parent.
    let f : Merkle.Position → Digest := fun p => node publicParam seed leaves p.level p.index
    have children := Merkle.ordered_sibling f ⟨z, e.toNat / 2 ^ z⟩
    unfold Merkle.ordered at children
    simp only [f, Merkle.Position.left_level, Merkle.Position.left_index,
      Merkle.Position.right_level, Merkle.Position.right_index, Merkle.Position.parent_level,
      Merkle.Position.parent_index, Merkle.Position.sibling_level, Merkle.Position.sibling_index,
      Nat.add_sub_cancel] at children
    simp only [Merkle.Position.parent]
    split
    · rename_i isLeft
      simp only [isLeft, ↓reduceIte, Prod.mk.injEq] at children
      rw [children.1, children.2]
    · rename_i isRight
      simp only [isRight, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at children
      rw [children.1, children.2]

/-- A covered leaf and its path climb to the root of the key's tree. -/
theorem climb_path {publicParam : Digest} {seed : Seed} {leaves : KeyLeaves} {e : UInt32}
    (inside : leaves.covers 0 e.toNat) :
    (Merkle.climb (nodeHash (m := Id) digest publicParam) ⟨0, e.toNat⟩
      (oneTimeLeaf publicParam seed e) (path publicParam seed leaves e.toNat).toList).run =
      node publicParam seed leaves 32 0 := by
  have climbed := climb_take (seed := seed) (publicParam := publicParam) inside 32 (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at climbed
  rw [climbed, Nat.div_eq_of_lt e.toNat_lt]

/-- Every signature that the signer makes verifies under the public key of its seed and range. -/
theorem verify_sign {seed : Seed} {leaves : KeyLeaves} {e : UInt32} {message : Message}
    {sig : Signature} (signed : sign seed leaves e message = some sig) :
    verify (publicKey seed leaves) message sig = true := by
  unfold sign at signed
  split at signed
  case isFalse => simp at signed
  rename_i inside
  dsimp only at signed
  -- The key the one-time signature reads is the public key.
  rw [climb_path (covers_zero_of_contains inside)] at signed
  change (oneTimeSign (publicKey seed leaves) seed (keyValues seed leaves).2 e message).map _ =
    some sig at signed
  obtain ⟨⟨randomizer, chainValues⟩, made, rfl⟩ := Option.map_eq_some_iff.mp signed
  unfold oneTimeSign at made
  obtain ⟨⟨found, x⟩, search, values⟩ := Option.map_eq_some_iff.mp made
  simp only [Prod.mk.injEq] at values
  obtain ⟨rfl, rfl⟩ := values
  -- The search returns a randomizer whose digest is the codeword.
  have tested := Wots.findFirst_some _ _ _ _ search
  rw [Id.run_map] at tested
  unfold verify verifyWith
  rw [Id.run_bind, tested]
  simp only [Id.run_bind]
  -- Completing each revealed chain reaches the end of the full chain.
  have ends : (HashSig.ofFnInOrder (m := Id) 80 fun i =>
      walk (publicKey seed leaves).publicParam e i x[i] (3 - x[i].val)
        (by have := x[i].isLt; omega) (Vector.ofFn fun j =>
          (walk (publicKey seed leaves).publicParam e j 0 x[j].val
            (by have := x[j].isLt; omega)
            (wotsSecrets (publicKey seed leaves).publicParam seed e)[j]).run)[i]).run =
      Vector.ofFn fun i => (walk (publicKey seed leaves).publicParam e i 0 3 (by omega)
        (wotsSecrets (publicKey seed leaves).publicParam seed e)[i]).run := by
    apply Vector.ext
    intro i hi
    rw [HashSig.getElem_ofFnInOrder, Vector.getElem_ofFn]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    exact chain_reveal_end _ _ _ _ _
  rw [ends]
  -- The leaf is the one-time key's, and its path climbs to the root of the public key.
  have leaf : (leafHash (m := Id) digest (publicKey seed leaves).publicParam e
      (Vector.ofFn fun i => (walk (publicKey seed leaves).publicParam e i 0 3 (by omega)
        (wotsSecrets (publicKey seed leaves).publicParam seed e)[i]).run)).run =
      oneTimeLeaf (keyValues seed leaves).1 seed e := rfl
  rw [leaf]
  have param : (publicKey seed leaves).publicParam = (keyValues seed leaves).1 := rfl
  have root : (publicKey seed leaves).root = node (keyValues seed leaves).1 seed leaves 32 0 := rfl
  simp only [param, root, Id.run_pure]
  rw [climb_path (covers_zero_of_contains inside)]
  exact decide_eq_true rfl

/-- The signer records the selected leaf in every signature it makes. -/
theorem sign_leafIndex {seed : Seed} {leaves : KeyLeaves} {e : UInt32} {message : Message}
    {sig : Signature} (signed : sign seed leaves e message = some sig) : sig.leafIndex = e := by
  unfold sign at signed
  split at signed
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp signed
    rfl
  · simp at signed

@[simp] theorem size_encodeSignature (sig : Signature) : (encodeSignature sig).size = 2264 := by
  simp [encodeSignature]

/-- The wire bytes of a signature, as a vector, are its encoding. -/
theorem packBytes_signatureBytes (sig : Signature) :
    bytesOfVector (signatureBytes sig) = encodeSignature sig := by
  apply ByteArray.ext
  simp only [signatureBytes, encodeSignature, bytesOfVector, ByteArray.data_append]
  change (((toBE 4 sig.leafIndex.toNat).toArray ++ sig.randomizer.toArray) ++
    sig.chainValues.flatten.toArray) ++ sig.path.flatten.toArray = _
  simp only [Array.append_assoc]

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
    simp only [readBytes, Vector.getElem_ofFn, encodePublicKey]
    rw [ByteArray.getElem_append_right (by simp)]
    simp [bytesOfVector, Nat.add_comm 20 i]
  · apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn, Nat.zero_add, encodePublicKey]
    rw [ByteArray.getElem_append_left (by simpa using hi)]
    rfl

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
        toBE 4 sig.leafIndex.toNat := by
      apply Vector.ext
      intro i hi
      simp only [readBytes, Vector.getElem_ofFn, Nat.zero_add, encodeSignature]
      rw [ByteArray.getElem_append_left (by simp; omega),
        ByteArray.getElem_append_left (by simp; omega),
        ByteArray.getElem_append_left (by simpa using hi)]
      rfl
    rw [index, ofBE_toBE, Nat.mod_eq_of_lt sig.leafIndex.toNat_lt, UInt32.ofNat_toNat]
  · apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn, encodeSignature]
    rw [ByteArray.getElem_append_left (by simp; omega),
      ByteArray.getElem_append_left (by simp; omega),
      ByteArray.getElem_append_right (by simp)]
    simp [bytesOfVector, Nat.add_comm 4 i]
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp only [readBytes, Vector.getElem_ofFn, encodeSignature]
    rw [ByteArray.getElem_append_left (by simp; omega),
      ByteArray.getElem_append_right (by simp; omega)]
    simp only [ByteArray.size_append, size_bytesOfVector]
    change sig.chainValues.flatten[24 + 20 * i + j - (4 + 20)]'(by omega) =
      sig.chainValues[i][j]
    rw [Vector.getElem_flatten]
    have row : (24 + 20 * i + j - (4 + 20)) / 20 = i := by omega
    have col : (24 + 20 * i + j - (4 + 20)) % 20 = j := by omega
    simp only [row, col]
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp only [readBytes, Vector.getElem_ofFn, encodeSignature]
    rw [ByteArray.getElem_append_right (by simp; omega)]
    simp only [ByteArray.size_append, size_bytesOfVector]
    change sig.path.flatten[1624 + 20 * i + j - (4 + 20 + 80 * 20)]'(by omega) =
      sig.path[i][j]
    rw [Vector.getElem_flatten]
    have row : (1624 + 20 * i + j - (4 + 20 + 80 * 20)) / 20 = i := by omega
    have col : (1624 + 20 * i + j - (4 + 20 + 80 * 20)) % 20 = j := by omega
    simp only [row, col]

end EthLib.Cryptography.Xmss.SingleTree
