module

public import Std

/-!
# Cycles before the fork's target filter

For consensus-specs #5987, an edge records a non-self registration, including a stale one.
The new target has a self-registration and hence no outgoing edge before the write.
Raising only its rank preserves every old inequality and makes the new one strict.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

variable {ι : Type}

/-- A strict ranking of all stored non-self registrations. -/
def Ranked (edges : ι → ι → Prop) : Prop :=
  ∃ rank : ι → Nat, ∀ s t, edges s t → rank s < rank t

/-- No pending registrations are needed to start the induction. -/
theorem ranked_empty : Ranked (fun (_ _ : ι) => False) :=
  ⟨fun _ => 0, by simp⟩

/-- Cancellation, exit and filtering only remove edges. -/
theorem Ranked.remove {before after : ι → ι → Prop} (h : Ranked before)
    (sub : ∀ s t, after s t → before s t) : Ranked after := by
  obtain ⟨rank, lt⟩ := h
  exact ⟨rank, fun s t e => lt s t (sub s t e)⟩

/-- Writing a non-self registration cannot close a cycle, even if its source has incoming edges. -/
theorem Ranked.write [DecidableEq ι] {before after : ι → ι → Prop} (h : Ranked before)
    {s t : ι} (distinct : s ≠ t) (self : ∀ u, ¬ before t u)
    (frame : ∀ i j, after i j → before i j ∨ (i = s ∧ j = t)) : Ranked after := by
  obtain ⟨rank, lt⟩ := h
  refine ⟨fun i => if i = t then max (rank t) (rank s + 1) else rank i, ?_⟩
  intro i j e
  rcases frame i j e with old | ⟨rfl, rfl⟩
  · have ne : i ≠ t := fun eq => self j (eq ▸ old)
    simp only [ite_eq_right ne]
    split
    · subst j
      exact Nat.lt_of_lt_of_le (lt i t old) (Nat.le_max_left _ _)
    · exact lt i j old
  · simp only [ite_eq_right distinct, ↓reduceIte]
    exact Nat.le_max_right _ _

/-- A nonempty path of stored consolidation entries cannot return to its start. -/
theorem Ranked.noLoop {edges : ι → ι → Prop} (h : Ranked edges) {i : ι} :
    ¬ Relation.TransGen edges i i := by
  obtain ⟨rank, lt⟩ := h
  have path : ∀ {a b}, Relation.TransGen edges a b → rank a < rank b := by
    intro a b p
    induction p with
    | single e => exact lt _ _ e
    | tail _ e ih => exact Nat.lt_trans ih (lt _ _ e)
  exact fun p => Nat.lt_irrefl _ (path p)

end EthLib.Consensus.MassConsolidation
