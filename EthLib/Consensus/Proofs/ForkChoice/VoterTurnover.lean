module

public import EthLib.Consensus.Accessors

/-!
# Proofs: the voters that a core-only read drops

From PQ a store reads the voters of fork choice in a state as the attesting sets of the state's epoch
`S` and the next `T` while it is on time, and as the core of `S` once it is delayed
(`getForkChoiceIndices`).

A voter of the first read that the second drops is in the orbit of `S`, in the orbit of `T`, or in
the core of `T` but not in the core of `S`.

This is a statement about the sets alone, with no store and no balance.
SourceWindowMargin (`voterLossIn`) and MarginDrift read it.
-/

@[expose] public section

namespace EthLib.Consensus

variable {preset : Preset}

/-- A member of `S` or `T` outside the core of `S` is in an orbit or in the core turnover. -/
theorem mem_turnover_of_not_core {S T : AttestingSet preset} {v : ValidatorIndex}
    (voter : v ∈ S.members ∨ v ∈ T.members) (notCore : v ∉ S.core.data.toList) :
    v ∈ S.orbit.data.toList ∨ v ∈ T.orbit.data.toList ∨
      (v ∈ T.core.data.toList ∧ v ∉ S.core.data.toList) := by
  simp only [AttestingSet.members, List.mem_mergeSort, List.mem_append] at voter
  rcases voter with (core | orbit) | (core | orbit)
  · exact absurd core notCore
  · exact .inl orbit
  · exact .inr (.inr ⟨core, notCore⟩)
  · exact .inr (.inl orbit)

end EthLib.Consensus
