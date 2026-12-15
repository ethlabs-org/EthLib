module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Transition.EpochPending
public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding

/-!
# From PQ a pending deposit can create a validator that is exited before it activates

Arbitrary-state control for the reserved replay of the PQ pending deposits.

From PQ a deposit with a new key that may not enter the attesting set creates a validator.

It sets that validator's exit to the current epoch, with the withdrawal delay after it.

`createdExited_order` shows that the new validator's activation is the far future, after its exit.

So the order `activationEpoch ≤ exitEpoch` that the reserved epoch replay carries fails at PQ.

This is the `PqUnqueuedExit` case, an activation of `FAR_FUTURE_EPOCH`.

`fundingDeposit_withdrawn` shows that a later top-up of it, once withdrawable, mints no token.

`raise_unfunded` shows that the effective-balance update then raises its effective balance.
-/

namespace EthLib.Consensus.CreatedExitedControl

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- The validator that the exit branch writes: the created one, exited at the current epoch. -/
theorem createdExited_written {state added after : BeaconState preset fork} {index : ValidatorIndex}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei} {v : Validator}
    {withdrawable : Epoch}
    (indexOk : getIndexForNewValidator state = .ok index)
    (add : addValidatorToRegistry state pubkey credentials amount xmssPubkey vrfRoot = .ok added)
    (found : getValidator added index = .ok v)
    (set : added.setValidator index
      { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := withdrawable } =
        .ok after) :
    after.validators.data[index.toNat]? = some
      { getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey vrfRoot with
        exitEpoch := getCurrentEpoch state, withdrawableEpoch := withdrawable } := by
  have read := getValidator_eq_ok_iff.mp found
  rw [addValidatorToRegistry_validators_eq_push add,
    (getIndexForNewValidator_ok_iff.mp indexOk).2] at read
  simp only [Array.getElem?_push_size, Option.some.injEq] at read
  subst read
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  simp [BeaconState.putValidator]

/-- The created validator's activation is the far future, after its exit at the current epoch. -/
theorem createdExited_order (pubkey : Cryptography.Bls.BLSPubkey) (credentials : Bytes32)
    (amount : Gwei) (current withdrawable : Epoch) (finite : current < FAR_FUTURE_EPOCH) :
    let w : Validator := { getValidatorFromDeposit preset fork pubkey credentials amount with
      exitEpoch := current, withdrawableEpoch := withdrawable }
    w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch < w.activationEpoch := by
  simp [getValidatorFromDeposit, finite]

/-- A deposit event funds nothing for a key that was withdrawable at its start.

So a top-up of a withdrawn created-exited key mints no endpoint token. -/
theorem fundingDeposit_withdrawn {e : DirectSafety.BalanceEvent preset}
    (only : ∀ i < e.after.state.validators.data.size,
      actualBalanceAt e.before i < actualBalanceAt e.after i →
      ∃ v, e.before.state.validators.data[i]? = some v ∧
        v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat) :
    DirectSafety.funding_deposit_credit e = 0 := by
  unfold DirectSafety.funding_deposit_credit
  split
  · apply Finset.sum_eq_zero
    intro i member
    by_cases raised : actualBalanceAt e.before i < actualBalanceAt e.after i
    · obtain ⟨v, found, due⟩ := only i (Finset.mem_range.mp member) raised
      simp [found, due]
    · split <;> omega
  · rfl

/-- On the minimal preset, an effective balance of zero rises to 32 ETH on a balance of 32 ETH.

The update of a key with no seat reads the largest effective balance as its cap. -/
theorem raise_unfunded :
    updatedEffectiveBalance Preset.minimal 32000000000 32000000000 0 = .ok 32000000000 := by
  rfl

#print axioms createdExited_written
#print axioms createdExited_order
#print axioms fundingDeposit_withdrawn
#print axioms raise_unfunded

end EthLib.Consensus.CreatedExitedControl
