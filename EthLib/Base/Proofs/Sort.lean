module

public import EthLib.Base.Sort

/-!
# `Base.Proofs.Sort`

Facts about `Base.mergeSort` and `Base.merge`, read from Lean core's sort through `mergeSort_eq`.
-/

@[expose] public section

namespace EthLib.Base

/-- `Base.mergeSort` permutes its list. -/
theorem mergeSort_perm {α : Type u} (xs : List α) (le : α → α → Bool) :
    (mergeSort xs le).Perm xs := by
  rw [mergeSort_eq]
  exact List.mergeSort_perm xs le

/-- `Base.mergeSort` has the members of its list. -/
theorem mem_mergeSort {α : Type u} {xs : List α} {le : α → α → Bool} {a : α} :
    a ∈ mergeSort xs le ↔ a ∈ xs := by
  rw [mergeSort_eq, List.mem_mergeSort]

/-- `Base.mergeSort` of a total, transitive order is sorted by it. -/
theorem pairwise_mergeSort {α : Type u} {le : α → α → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (xs : List α) : (mergeSort xs le).Pairwise (le · ·) := by
  rw [mergeSort_eq]
  exact List.pairwise_mergeSort trans total xs

/-- `Base.mergeSort` keeps the length. -/
theorem length_mergeSort {α : Type u} (xs : List α) (le : α → α → Bool) :
    (mergeSort xs le).length = xs.length := by
  rw [mergeSort_eq, List.length_mergeSort]

/-- `Base.merge` has the length of both lists. -/
theorem length_merge {α : Type u} (xs ys : List α) (le : α → α → Bool) :
    (merge xs ys le).length = xs.length + ys.length := by
  rw [merge_eq, List.length_merge]

end EthLib.Base
