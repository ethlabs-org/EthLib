module

public import EthLib.Consensus.Accessors

/-!
# Proofs: the voters that a core-only read drops

From PQ a store reads the voters of fork choice in a state with `getForkChoiceIndices`.

While it is on time, that read gives the attesting sets of the state's epoch `S` and the next `T`.

Once the store is delayed, the read gives the core of `S`.

Take a voter of the first read that the second drops.

It is in the orbit of `S`, in the orbit of `T`, or in the core of `T` but not in the core of `S`.

This is a statement about the sets alone, with no store and no balance.
SourceWindowMargin (`voterLossIn`) and MarginDrift read it.
-/

@[expose] public section

namespace EthLib.Consensus

variable {preset : Preset}

/-- The inclusive window has at most `n` slots, counting a reversed window as empty. -/
def WindowWithin (n : Nat) (first finish : Slot) : Prop :=
  finish.toNat + 1 ≤ first.toNat + n

/-- Restricting either end preserves the slot bound. -/
theorem WindowWithin.inner {n : Nat} {first finish low high : Slot}
    (short : WindowWithin n first finish) (left : first ≤ low) (right : high ≤ finish) :
    WindowWithin n low high := by
  unfold WindowWithin at *
  have := UInt64.le_iff_toNat_le.mp left
  have := UInt64.le_iff_toNat_le.mp right
  omega

/-- Slot numbers are 64 bits, so this bound includes every window. -/
theorem windowWithin_top (first finish : Slot) : WindowWithin (2 ^ 64) first finish := by
  unfold WindowWithin
  have := finish.toNat_lt
  omega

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
