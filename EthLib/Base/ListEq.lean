module

/-!
# `Base.ListEq`

Equality of vectors through their lists, which the kernel reduces cheaply.

Lean core compares arrays and vectors with `Array.isEqv`, which recurses well-foundedly.

The kernel reduces that recursion only by reducing a proof of accessibility for each element.

Comparing 2,264 bytes that way took over 8 GiB in the kernel, and as lists 0.8 GiB.

Both figures are the peak of `lake env lean` on a file holding only that comparison.

That made every PQ block costly to check in the kernel (pq-orbit-swarm task 469).

`Base.vectorBEq` is the Boolean equality of two vectors, through their lists.

`Base.vectorDecEq` decides the equality of two vectors through their lists.

The transition uses them where it compares vectors on the PQ slot and block paths.

`EthLib.Base.Proofs.ListEq` proves that both agree with Lean core's.
-/

@[expose] public section

namespace EthLib.Base

/-- The Boolean equality of two vectors, through their lists. -/
def vectorBEq {α : Type u} [BEq α] {n : Nat} (a b : Vector α n) : Bool :=
  a.toList == b.toList

/-- Whether two vectors are equal, decided through their lists. -/
def vectorDecEq {α : Type u} [DecidableEq α] {n : Nat} (a b : Vector α n) : Decidable (a = b) :=
  decidable_of_iff (a.toList = b.toList) Vector.toList_inj

end EthLib.Base
