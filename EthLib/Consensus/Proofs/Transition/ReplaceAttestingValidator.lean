module

public import EthLib.Consensus.Transition.PqDeposits

/-!
# Proofs: the handover of a seat reads the replaced record by its position

`replaceAttestingValidator` finds the record with `findFinIdx?`.

It sets the record with the bound that the position carries.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- The handover reaches the state that `findIdx?` and `modify` give.

The definition finds the record by `findFinIdx?`.

It sets the record with the bound that the index carries.

Both reach the same state, so the proofs follow the shorter form. -/
theorem replaceAttestingValidator_eq (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (replaced index : ValidatorIndex) (effectiveBalance : Gwei) :
    replaceAttestingValidator config state pq replaced index effectiveBalance =
      (do
        let (state, _) ← moveToAttestingSet config state pq index effectiveBalance
        let some entering := getAttesterRecord? state pq index | throw (.indexOutOfRange index)
        let records := (state.attesterRecords pq).data
        let some position := records.findIdx? (·.validatorIndex == replaced)
          | throw (.indexOutOfRange replaced)
        let records := records.modify position fun record =>
          { record with attesterExitEpoch := entering.attesterActivationEpoch }
        return { state with attesterRecords := fun _ => ⟨records⟩ }) := by
  unfold replaceAttestingValidator
  cases moveToAttestingSet config state pq index effectiveBalance with
  | error e => rfl
  | ok moved =>
    obtain ⟨m, b⟩ := moved
    simp only [bind, Except.bind]
    cases getAttesterRecord? m pq index with
    | none => rfl
    | some entering =>
      dsimp only
      rw [Array.findIdx?_eq_map_findFinIdx?_val]
      cases (m.attesterRecords pq).data.findFinIdx? (·.validatorIndex == replaced) with
      | none => rfl
      | some position =>
        simp [Array.modify, Array.modifyM, position.isLt]

end EthLib.Consensus
