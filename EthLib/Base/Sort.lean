module

/-!
# `Base.Sort`

A merge sort that the kernel reduces, equal to Lean core's `List.mergeSort`.

Lean core's `List.merge` recurses well-foundedly on a lexicographic order of its two lists.

The kernel cannot unfold that recursion, so `decide +kernel` gets stuck on any sort of two items.

That blocked every PQ epoch boundary in the kernel (pq-orbit-swarm task 443).

`Base.merge` recurses structurally on a fuel of the two lengths.

It keeps an accumulator, so compiled code does not grow the stack.

`Base.mergeSort` splits as Lean core's does, recursing on the length, and merges with `Base.merge`.

`Base.merge_eq` and `Base.mergeSort_eq` state that both equal Lean core's.
-/

@[expose] public section

namespace EthLib.Base

/-- Merge two lists, with at most `fuel` steps, onto the reverse of an accumulator. -/
def mergeAux {α : Type u} (le : α → α → Bool) : Nat → List α → List α → List α → List α
  | 0, xs, ys, acc => acc.reverseAux (xs ++ ys)
  | _ + 1, [], ys, acc => acc.reverseAux ys
  | _ + 1, x :: xs, [], acc => acc.reverseAux (x :: xs)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if le x y then mergeAux le fuel xs (y :: ys) (x :: acc)
    else mergeAux le fuel (x :: xs) ys (y :: acc)

/-- Lean core's `List.merge`, by structural recursion on the fuel `xs.length + ys.length`. -/
def merge {α : Type u} (xs ys : List α) (le : α → α → Bool := by exact fun a b => a ≤ b) :
    List α :=
  mergeAux le (xs.length + ys.length) xs ys []

set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
/-- Lean core's `List.mergeSort`, merging with `Base.merge`. -/
def mergeSort {α : Type u} : ∀ (xs : List α) (le : α → α → Bool := by exact fun a b => a ≤ b),
    List α
  | [], _ => []
  | [a], _ => [a]
  | a :: b :: xs, le =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩
    have first : lr.1.1.length < xs.length + 2 := by rw [lr.1.2]; simp; omega
    have second : lr.2.1.length < xs.length + 2 := by rw [lr.2.2]; simp; omega
    merge (mergeSort lr.1 le) (mergeSort lr.2 le) le
  termination_by xs => xs.length
  decreasing_by
    all_goals simp only [List.length_cons]
    · exact first
    · exact second

/-- With enough fuel, the merge onto an accumulator is Lean core's merge after its reverse. -/
theorem mergeAux_eq {α : Type u} (le : α → α → Bool) :
    ∀ (fuel : Nat) (xs ys acc : List α), xs.length + ys.length ≤ fuel →
      mergeAux le fuel xs ys acc = acc.reverse ++ List.merge xs ys le
  | 0, xs, ys, acc, enough => by
    obtain ⟨rfl, rfl⟩ : xs = [] ∧ ys = [] := by
      constructor <;> apply List.eq_nil_of_length_eq_zero <;> omega
    simp [mergeAux, List.reverseAux_eq]
  | _ + 1, [], ys, acc, _ => by simp [mergeAux, List.reverseAux_eq]
  | _ + 1, x :: xs, [], acc, _ => by simp [mergeAux, List.reverseAux_eq]
  | fuel + 1, x :: xs, y :: ys, acc, enough => by
    simp only [List.length_cons] at enough
    unfold mergeAux
    rw [List.cons_merge_cons]
    split
    · rw [mergeAux_eq le fuel xs (y :: ys) (x :: acc) (by simp; omega)]
      simp
    · rw [mergeAux_eq le fuel (x :: xs) ys (y :: acc) (by simp; omega)]
      simp

/-- `Base.merge` is Lean core's `List.merge`. -/
@[simp] theorem merge_eq {α : Type u} (xs ys : List α) (le : α → α → Bool) :
    merge xs ys le = List.merge xs ys le := by
  simpa [merge] using mergeAux_eq le (xs.length + ys.length) xs ys [] (Nat.le_refl _)

/-- `Base.mergeSort` is Lean core's `List.mergeSort`.

As a simp lemma it lets proofs about Lean core's sort read `Base.mergeSort`. -/
@[simp] theorem mergeSort_eq {α : Type u} (xs : List α) (le : α → α → Bool) :
    mergeSort xs le = xs.mergeSort le := by
  match xs with
  | [] => simp [mergeSort]
  | [a] => simp [mergeSort]
  | a :: b :: xs =>
    rw [mergeSort.eq_3, merge_eq]
    simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
    rw [mergeSort_eq, mergeSort_eq]
    conv => rhs; rw [← List.take_append_drop ((xs.length + 2 + 1) / 2) (a :: b :: xs)]
    rw [List.mergeSort_append] <;> simp <;> omega
  termination_by xs.length
  decreasing_by all_goals simp; omega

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
