module

public import EthLib.Cryptography.Proofs.Hash.Sha256List
public import EthLib.Serialization.Proofs.Ssz.Merkle.Hasher
public import EthLib.Serialization.Proofs.Ssz.Merkle.Tree
public import EthLib.Serialization.Proofs.Ssz.Typed.Class

/-!
# The SSZ hasher over SHA-256 on lists, for the kernel

`sha256Hasher` hashes with the library's SHA-256, which the kernel reduces slowly.

`listHasher` hashes with `hashList`, the same function over lists.

It also computes the zero subtrees with that function.

`listHasher_eq` shows the two hashers are equal.

So a root computed with one is the root computed with the other.

A witness checks a root with `decide +kernel` stated with `listHasher`.

It transfers that root by `hashTreeRoot_eq_listHasher`, or `SszType.hashTreeRoot_eq_listHasher`.

The library never imports this module.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open EthLib.Cryptography.Hash

/-- Two nodes folded into their parent with SHA-256 on lists. -/
def combineList (left right : Bytes) : Bytes := Sha256.hashList (left ++ right)

/-- The SSZ hasher of SHA-256 on lists, with the zero subtrees computed by it. -/
def listHasher : Hasher Id := ⟨Sha256.hashList, fun depth => zeroRoot combineList zeroChunk depth⟩

/-- **The hasher on lists is the library's SHA-256 hasher.** -/
theorem listHasher_eq : listHasher = sha256Hasher := by
  have same : Sha256.hashList = Sha256.hash := funext fun m => (Sha256.hash_eq_hashList m).symm
  have combined : combineList = combine := by
    funext left right
    rw [combineList, combine_eq, same]
  unfold listHasher sha256Hasher
  rw [same, combined]
  congr 1
  funext depth
  rw [zeroSubtree_eq]

/-- The root of an untyped value is its root computed with the hasher on lists. -/
theorem hashTreeRoot_eq_listHasher (shape : Desc) (value : Value) :
    hashTreeRoot shape value = (hashTreeRootM listHasher shape value).run := by
  rw [listHasher_eq]
  rfl

/-- The zero subtree of a depth, folded with SHA-256 on lists. -/
theorem zeroSubtree_eq_combineList (depth : Nat) :
    zeroSubtree depth = zeroRoot combineList zeroChunk depth := by
  have same := congrArg (fun hasher : Hasher Id => hasher.zeroSubtree depth) listHasher_eq
  exact same.symm

/-- The 32-byte root of a value whose root is its codec's, computed with the hasher on lists. -/
theorem SszType.hashTreeRoot_eq_listHasher {α : Type} [SszType α] [LawfulSszProjection α] (a : α) :
    SszType.hashTreeRoot a =
      (do toChunk (← (hashTreeRootM listHasher (SszType.desc α) (SszType.toValue a)).run)) := by
  rw [SszType.hashTreeRoot, LawfulSszProjection.root_eq, Ssz.hashTreeRoot_eq_listHasher]

end EthLib.Serialization.Ssz
