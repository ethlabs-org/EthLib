module

public import EthLib.Consensus.Proofs.Transition.Operations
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

/-- Requests below the activation minimum or above the Izar cap fall back to the cap.

Within the inclusive range the deposit maximum is the exact product, even at the cap.

Credential byte 1 is the low byte and byte 2 the high byte of the increment count. -/
theorem depositCap_cases :
    let requested := (credentials[1].toNat + 256 * credentials[2].toNat) *
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    ((requested < preset.MIN_ACTIVATION_BALANCE.toNat ∨
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < requested) ∧
      getDepositMaxEffectiveBalance preset credentials = preset.MAX_EFFECTIVE_BALANCE_IZAR) ∨
    (preset.MIN_ACTIVATION_BALANCE.toNat ≤ requested ∧
      requested ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ∧
      (getDepositMaxEffectiveBalance preset credentials).toNat = requested) := by
  unfold getDepositMaxEffectiveBalance
  dsimp only
  split
  · rename_i outside
    simp only [Bool.or_eq_true, decide_eq_true_eq] at outside
    exact .inl ⟨outside, rfl⟩
  · rename_i valid
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at valid
    have fits := Nat.lt_of_le_of_lt valid.2 preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat_lt
    exact .inr ⟨valid.1, valid.2, UInt64.toNat_ofNat_of_lt' fits⟩

-- Mainnet requests in ETH, encoded as low and high bytes of the increment count.
private def mainnetDepositCap (lo hi : UInt8) : Gwei :=
  getDepositMaxEffectiveBalance Preset.mainnet (((Vector.replicate 32 0).set 1 lo).set 2 hi)

example : mainnetDepositCap 0x00 0x08 = 2048 * 10 ^ 9 := by decide +kernel
example : mainnetDepositCap 0x1f 0x00 = 8192 * 10 ^ 9 := by decide +kernel
example : mainnetDepositCap 0x20 0x00 = 32 * 10 ^ 9 := by decide +kernel
example : mainnetDepositCap 0xff 0x1f = 8191 * 10 ^ 9 := by decide +kernel
example : mainnetDepositCap 0x00 0x20 = 8192 * 10 ^ 9 := by decide +kernel
example : mainnetDepositCap 0x01 0x20 = 8192 * 10 ^ 9 := by decide +kernel

/-- The deposit maximum never exceeds the Izar cap. -/
theorem getDepositMaxEffectiveBalance_le_izar :
    getDepositMaxEffectiveBalance preset credentials ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  rcases depositCap_cases (preset := preset) (credentials := credentials) with
    ⟨_, fallback⟩ | ⟨_, high, product⟩
  · rw [fallback]
    exact UInt64.le_refl _
  · rw [UInt64.le_iff_toNat_le, product]
    exact high

/-- A deposit stores a whole number of increments if the fallback cap is aligned. -/
theorem getDepositMaxEffectiveBalance_aligned
    (aligned : preset.MAX_EFFECTIVE_BALANCE_IZAR % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    getDepositMaxEffectiveBalance preset credentials % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  rcases depositCap_cases (preset := preset) (credentials := credentials) with
    ⟨_, fallback⟩ | ⟨_, _, product⟩
  · rwa [fallback]
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, product]
    simp

variable {pubkey : BLSPubkey} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}

/-- From Izar on, the new validator stores a bounded maximum. -/
theorem getValidatorFromDeposit_maxEffectiveBalance_le_izar (izar : .pq ≤ fork) :
    (validatorOfDeposit preset fork pubkey credentials amount xmssPubkey
      vrfRoot).maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  simp only [validatorOfDeposit, validatorOfRounded, izar, ↓reduceIte]
  exact getDepositMaxEffectiveBalance_le_izar

/-- From Izar on, the new validator stores an aligned maximum if the preset cap is aligned. -/
theorem getValidatorFromDeposit_maxEffectiveBalance_aligned (izar : .pq ≤ fork)
    (aligned : preset.MAX_EFFECTIVE_BALANCE_IZAR % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    (validatorOfDeposit preset fork pubkey credentials amount xmssPubkey
      vrfRoot).maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  simp only [validatorOfDeposit, validatorOfRounded, izar, ↓reduceIte]
  exact getDepositMaxEffectiveBalance_aligned aligned

private theorem mapError_ok_iff {α ε δ : Type} {result : Except ε α} {f : ε → δ} {a : α} :
    result.mapError f = .ok a ↔ result = .ok a := by
  cases result <;> simp [Except.mapError]

/-- A successful Izar insertion preserves the bound and alignment of every stored maximum. -/
theorem addValidatorToRegistry_maxEffectiveBalance_izar {state after : BeaconState preset fork}
    -- The Izar rules apply at this fork.
    (izar : .pq ≤ fork)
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
  obtain ⟨_, indexOk, _, created, _, validatorsOk, _, _, _, _, _, _, _, _, rfl⟩ := computed
  simp only [liftArith, mapError_ok_iff, getValidatorFromDeposit_ok_iff] at created
  obtain ⟨-, rfl⟩ := created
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
