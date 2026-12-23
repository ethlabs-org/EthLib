module

public import EthLib.Consensus.Mutators

/-!
# Kernel controls for the Heze swap-remove of PQ registrations

Each control evaluates `swapRemoveRegistration` on constructed lists of owners.

None builds a state or a run.
-/

namespace EthLib.Consensus.HezeSwapRemoveControls

/-- The first entry of owner 2 is removed, and the last entry 4 moves into its slot.

Removing every entry of owner 2 in order would give `#[1, 3, 4]` instead. -/
theorem removes_first_and_moves_last :
    swapRemoveRegistration #[1, 2, 3, 2, 4] (· == 2) = #[1, 4, 3, 2] := by
  have first : #[1, 2, 3, 2, 4].findFinIdx? (· == 2) = some ⟨1, by decide⟩ :=
    Array.findFinIdx?_eq_some_iff.mpr ⟨by decide, by decide⟩
  rw [swapRemoveRegistration, first]
  decide

/-- With two entries for one owner, the second survives the removal.

This refutes the old preservation of `RegisteredValidatorsEligible` through an exit.

That preservation had no premise of distinct owners.

The surviving entry names the validator that has just exited. -/
theorem duplicate_owner_survives :
    swapRemoveRegistration #[7, 7] (· == 7) = #[7] := by
  have first : #[7, 7].findFinIdx? (· == 7) = some ⟨0, by decide⟩ :=
    Array.findFinIdx?_eq_some_iff.mpr ⟨by decide, by decide⟩
  rw [swapRemoveRegistration, first]
  decide

/-- An owner without an entry leaves the entries unchanged. -/
theorem absent_owner_keeps :
    swapRemoveRegistration #[1, 2, 3] (· == 5) = #[1, 2, 3] := by
  have none : #[1, 2, 3].findFinIdx? (· == 5) = none :=
    Array.findFinIdx?_eq_none_iff.mpr (by decide)
  rw [swapRemoveRegistration, none]

end EthLib.Consensus.HezeSwapRemoveControls
