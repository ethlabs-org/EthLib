module

public import EthLib.Consensus.Transition.Requests
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# Proofs: the positions of a registry whose stored maximum differs between two states
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset} {fork : Fork}

/-- The positions of a registry whose stored maximum differs at a later state. -/
def capsMoved (s t : BeaconState preset fork) : Finset Nat :=
  (Finset.range s.validators.data.size).filter fun i =>
    (s.validators.data[i]?).map Validator.maxEffectiveBalance ≠
      (t.validators.data[i]?).map Validator.maxEffectiveBalance

/-- No maximum moves between equal registries. -/
theorem capsMoved_of_data {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data) : capsMoved s t = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun i _ moved => moved ?_
  rw [same]

/-- A maximum that moves over two steps moves in one of them. -/
theorem capsMoved_trans {s m t : BeaconState preset fork}
    (grows : s.validators.data.size ≤ m.validators.data.size) :
    capsMoved s t ⊆ capsMoved s m ∪ capsMoved m t := by
  intro i member
  obtain ⟨inside, moved⟩ := Finset.mem_filter.mp member
  have inside := Finset.mem_range.mp inside
  simp only [capsMoved, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  by_cases first : (s.validators.data[i]?).map Validator.maxEffectiveBalance =
      (m.validators.data[i]?).map Validator.maxEffectiveBalance
  · exact .inr ⟨Nat.lt_of_lt_of_le inside grows, fun second => moved (first.trans second)⟩
  · exact .inl ⟨inside, first⟩

end EthLib.Consensus.StakeFall
