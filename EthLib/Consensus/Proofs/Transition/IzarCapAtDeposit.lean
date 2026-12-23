module

public import EthLib.Consensus.Transition.Operations
import EthLib.Base.Proofs.Uint64
import Batteries.Data.UInt

/-!
# The maximum stored at an Izar deposit

The requested maximum is a whole number of increments. An out-of-range request takes the preset cap.
-/

public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Fork} {credentials : Bytes32}

/-- The deposit maximum is the Izar cap or the bounded product checked before conversion.

Credential byte 1 is the low byte and byte 2 the high byte of the increment count. -/
theorem depositCap_cases :
    getDepositMaxEffectiveBalance preset credentials = preset.MAX_EFFECTIVE_BALANCE_IZAR ∨
      ((getDepositMaxEffectiveBalance preset credentials).toNat =
        (credentials[1].toNat + 256 * credentials[2].toNat) *
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
        getDepositMaxEffectiveBalance preset credentials ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) := by
  unfold getDepositMaxEffectiveBalance
  dsimp only
  split
  · exact .inl rfl
  · rename_i valid
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at valid
    have fits := Nat.lt_of_le_of_lt valid.2 preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat_lt
    right
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' fits]
    exact ⟨rfl, valid.2⟩

/-- The deposit maximum never exceeds the Izar cap. -/
theorem getDepositMaxEffectiveBalance_le_izar :
    getDepositMaxEffectiveBalance preset credentials ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  rcases depositCap_cases (preset := preset) (credentials := credentials) with fallback | valid
  · rw [fallback]
    exact UInt64.le_refl _
  · exact valid.2

/-- A deposit stores a whole number of increments if the fallback cap is aligned. -/
theorem getDepositMaxEffectiveBalance_aligned
    (aligned : preset.MAX_EFFECTIVE_BALANCE_IZAR % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    getDepositMaxEffectiveBalance preset credentials % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  rcases depositCap_cases (preset := preset) (credentials := credentials) with fallback | valid
  · rwa [fallback]
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, valid.1]
    simp

variable {pubkey : BLSPubkey} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}

/-- From Izar on, the new validator stores a bounded maximum. -/
theorem getValidatorFromDeposit_maxEffectiveBalance_le_izar (izar : .izar ≤ fork) :
    (getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey
      vrfRoot).maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  simp only [getValidatorFromDeposit, izar, ↓reduceIte]
  exact getDepositMaxEffectiveBalance_le_izar

/-- From Izar on, the new validator stores an aligned maximum if the preset cap is aligned. -/
theorem getValidatorFromDeposit_maxEffectiveBalance_aligned (izar : .izar ≤ fork)
    (aligned : preset.MAX_EFFECTIVE_BALANCE_IZAR % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    (getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey
      vrfRoot).maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  simp only [getValidatorFromDeposit, izar, ↓reduceIte]
  exact getDepositMaxEffectiveBalance_aligned aligned

private theorem mapError_ok_iff {α ε δ : Type} {result : Except ε α} {f : ε → δ} {a : α} :
    result.mapError f = .ok a ↔ result = .ok a := by
  cases result <;> simp [Except.mapError]

/-- A successful Izar insertion preserves the bound and alignment of every stored maximum. -/
theorem addValidatorToRegistry_maxEffectiveBalance_izar {state after : BeaconState preset fork}
    (izar : .izar ≤ fork)
    (aligned : preset.MAX_EFFECTIVE_BALANCE_IZAR % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (before : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
        v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (computed : addValidatorToRegistry state pubkey credentials amount xmssPubkey vrfRoot
      = .ok after) :
    ∀ v ∈ after.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) izar
  simp only [addValidatorToRegistry, dite_eq_left altair, addValidatorToRegistryAltair,
    liftAccessor, mapError_ok_iff, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, indexOk, _, validatorsOk, _, _, _, _, _, _, _, _, rfl⟩ := computed
  -- The new index is the registry length, so the write appends rather than replacing a member.
  simp only [getIndexForNewValidator, liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at indexOk
  simp only [setOrAppendRooted, indexOk.2, ↓reduceIte] at validatorsOk
  split at validatorsOk
  · cases validatorsOk
    intro v member
    rcases Array.mem_push.mp member with old | rfl
    · exact before v old
    · exact ⟨getValidatorFromDeposit_maxEffectiveBalance_le_izar izar,
        getValidatorFromDeposit_maxEffectiveBalance_aligned izar aligned⟩
  · cases validatorsOk

end EthLib.Consensus
