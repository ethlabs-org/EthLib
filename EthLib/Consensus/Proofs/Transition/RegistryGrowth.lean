module

public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds

/-!
# Proofs: the registry grows by a bounded number of validators per epoch along a run

Only two paths append to the registry of validators.

- Before Gloas, a block's deposits of the deposit contract, at most `MAX_DEPOSITS` a block.
- From Electra, the pending deposits of the epoch pass, at most `MAX_PENDING_DEPOSITS_PER_EPOCH`.

Upgrades keep the size of the registry (`upgradeNext_validators_size_eq`).

Deposit requests only queue, builder deposits join the builders, and registrations are lists apart.

A run has at most one block per slot (`Run.blockCount_le_epochs`).

So along a run the registry grows by at most `MAX_DEPOSITS · SLOTS_PER_EPOCH` per epoch it touches.

It grows by at most `MAX_PENDING_DEPOSITS_PER_EPOCH` more for each epoch it crosses.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A block carries at most `MAX_DEPOSITS` deposits of the deposit contract.

From Gloas it carries none. -/
theorem blockDepositCount_le {fork : Fork} (body : BeaconBlockBody preset fork) :
    blockDepositCount body ≤ preset.MAX_DEPOSITS.toNat := by
  unfold blockDepositCount
  split
  · rename_i before
    have bound := (body.deposits (Nat.lt_trans before (by decide))).bound
    have notGloas : ¬ Fork.glamsterdam ≤ fork := Nat.not_le_of_lt before
    simpa only [notGloas, ↓reduceIte] using bound
  · exact Nat.zero_le _

/-- A slot with its upgrades adds at most one epoch of pending deposits per epoch it crosses.

It does not move the current epoch back. -/
theorem advanceSlotAcross_validators_size_le {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) :
    (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      y.state.validators.data.size ≤ x.state.validators.data.size +
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  -- The upgrades keep the size of the registry and the slot.
  have size : y.state.validators.data.size = advanced.validators.data.size :=
    processUpgrades_induction
      (property := fun u => u.state.validators.data.size = advanced.validators.data.size)
      (fun prior stepOk => (upgradeNext_validators_size_eq stepOk).trans prior) rfl upgraded
  have epoch : getCurrentEpoch y.state = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [processUpgrades_slot upgraded]
  have grow := advanceSlot_validators_size_le advancedOk
  have later : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch advanced).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlot_slot advancedOk]
    exact Nat.div_le_div_right (Nat.le_succ _)
  rw [size, epoch]
  exact ⟨later, grow⟩

/-- A block step adds at most `MAX_DEPOSITS` validators.

A slot step adds at most an epoch of pending deposits for each epoch it crosses.

It does not move the current epoch back. -/
theorem Step.validators_size_le {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      y.state.validators.data.size ≤ x.state.validators.data.size +
        preset.MAX_DEPOSITS.toNat * (Run.nil.snoc step).blockCount +
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  cases step with
  | slot ok =>
    obtain ⟨later, grow⟩ := advanceSlotAcross_validators_size_le ok
    simp only [Run.blockCount, Nat.mul_zero, Nat.add_zero]
    exact ⟨later, grow⟩
  | @block fork before after engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have grow := processBlock_validators_size_le blockRun.processedOk
    have deposits := blockDepositCount_le signed.message.body
    -- A block keeps the slot, so the epoch.
    have epoch : getCurrentEpoch blockRun.result = getCurrentEpoch before := by
      unfold getCurrentEpoch
      rw [(frame_processBlock blockRun.processedOk).slot]
    simp only [Run.blockCount, epoch, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
      Nat.mul_one]
    exact ⟨Nat.le_refl _, by dsimp only [ApplySignedBlockRun.result] at grow ⊢; omega⟩

/-- Along a run the registry grows by at most `MAX_DEPOSITS` for each block.

It grows by at most `MAX_PENDING_DEPOSITS_PER_EPOCH` more for each epoch it crosses. -/
theorem Run.validators_size_le_blocks {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      y.state.validators.data.size ≤ x.state.validators.data.size +
        preset.MAX_DEPOSITS.toNat * run.blockCount +
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  induction run with
  | nil => simp [Run.blockCount]
  | @snoc middle last pre step ih =>
    obtain ⟨early, before⟩ := ih
    obtain ⟨late, after⟩ := step.validators_size_le
    have count : (pre.snoc step).blockCount = pre.blockCount + (Run.nil.snoc step).blockCount := by
      cases step <;> simp [Run.blockCount]
    have split : ((getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat) *
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat =
        ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
        ((getCurrentEpoch last.state).toNat - (getCurrentEpoch middle.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
      rw [← Nat.add_mul]
      congr 1
      omega
    refine ⟨early.trans late, ?_⟩
    rw [count, Nat.mul_add, split]
    omega

/-- Along a run the registry grows by at most `MAX_DEPOSITS · SLOTS_PER_EPOCH` per epoch it touches.

It grows by at most `MAX_PENDING_DEPOSITS_PER_EPOCH` more for each epoch it crosses.

The first term counts the deposits of the deposit contract, which only blocks before Gloas carry.

The second counts the pending deposits of the epoch pass.

It holds on a run from any state, at every fork. -/
theorem Run.validators_size_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    y.state.validators.data.size ≤ x.state.validators.data.size +
      preset.MAX_DEPOSITS.toNat *
        (((getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch x.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat) +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) := by
  obtain ⟨-, grow⟩ := run.validators_size_le_blocks
  have blocks := Nat.mul_le_mul_left preset.MAX_DEPOSITS.toNat
    (run.blockCount_le_epochs positive)
  rw [Nat.mul_comm preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat]
  omega

end EthLib.Consensus
