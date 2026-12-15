module

public import EthLib.Base.ListEq

/-!
# Proofs: `ListEq`

The comparisons of `Base.ListEq` agree with Lean core's Boolean and decided equality on vectors.
-/

@[expose] public section

namespace EthLib.Base

/-- `vectorBEq` is Lean core's Boolean equality on vectors. -/
@[simp] theorem vectorBEq_eq_beq {α : Type u} [BEq α] {n : Nat} (a b : Vector α n) :
    vectorBEq a b = (a == b) := by
  rcases a with ⟨a, rfl⟩
  rcases b with ⟨b, sized⟩
  simp only [vectorBEq, Vector.toList_mk, Vector.mk_beq_mk]
  exact Array.beq_toList a b

/-- With a lawful Boolean equality, `vectorBEq` holds exactly when the vectors are equal. -/
theorem vectorBEq_iff_eq {α : Type u} [BEq α] [LawfulBEq α] {n : Nat} {a b : Vector α n} :
    vectorBEq a b = true ↔ a = b := by
  rw [vectorBEq_eq_beq, beq_iff_eq]

/-- `vectorDecEq` decides as Lean core's instance does. -/
theorem decide_vectorDecEq {α : Type u} [DecidableEq α] {n : Nat} (a b : Vector α n) :
    @decide (a = b) (vectorDecEq a b) = decide (a = b) := by
  exact decide_eq_decide.mpr Iff.rfl

end EthLib.Base
