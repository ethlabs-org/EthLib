module

public import EthLib.Consensus.Proofs.Transition.Requests

/-!
# The frozen raise stays within the amount a pending consolidation moves

Arbitrary-state control for the reserved replay of the PQ pending consolidations.

From PQ the pass also raises the effective balance of a seatless reserve target (dd4341ea7).

The reserve cut and the endpoint covers bound an effective balance by tokens at the endpoint.

`OwnedTransfer` gives the target the `min(b, e)` tokens of the payment, all at the endpoint.

`frozenRaise_le_amount` shows, for every state, that the raise adds at most the moved amount.

So the raise does not break the reserve cut or the covers: the target gains as many tokens.

The proofs of the reserved replay still read an unchanged registry across the pass.
-/

namespace EthLib.Consensus.FrozenRaiseCoverControl

open Base Uint64

/-- The frozen raise adds at most the moved amount to the effective balance of its target. -/
theorem frozenRaise_le_amount {preset : Preset} {fork : Fork} {pq : .pq ≤ fork}
    {index : ValidatorIndex} {amount : Gwei} {state after : BeaconState preset fork}
    {v : Validator} (found : state.validators.data[index.toNat]? = some v)
    (computed : increaseFrozenEffectiveBalance state pq index amount = .ok after) :
    ∃ w, getValidator after index = .ok w ∧
      w.effectiveBalance.toNat ≤ v.effectiveBalance.toNat + amount.toNat := by
  unfold increaseFrozenEffectiveBalance at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  have read : getValidator state index = .ok v := getValidator_eq_ok_iff.mpr found
  rw [read] at computed
  dsimp only at computed
  split at computed
  · cases computed
    exact ⟨v, read, Nat.le_add_right _ _⟩
  split at computed
  · cases computed
    exact ⟨v, read, Nat.le_add_right _ _⟩
  split at computed
  · cases computed
  rename_i sum sumOk
  simp only [liftArith, mapError_ok_iff] at sumOk
  obtain ⟨_, sumNat⟩ := addChecked_ok_iff.mp sumOk
  obtain ⟨inside, rfl⟩ := setValidator_ok computed
  refine ⟨_, getValidator_putValidator_self inside _, ?_⟩
  -- The raise is `sum - amount mod increment`, capped at the largest effective balance.
  have rest : (amount % preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ amount.toNat := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_le _ _
  have below : amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ sum :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  have capped : (min (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
      (getMaxEffectiveBalance preset v)).toNat ≤
      (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT).toNat :=
    UInt64.le_iff_toNat_le.mp (by
      rw [UInt64.min_def]
      split
      · exact UInt64.le_refl _
      · rename_i over
        rw [UInt64.le_iff_toNat_le] at over ⊢
        omega)
  have dropped := UInt64.toNat_sub_of_le _ _ below
  simp only at capped ⊢
  omega

#print axioms frozenRaise_le_amount

end EthLib.Consensus.FrozenRaiseCoverControl
