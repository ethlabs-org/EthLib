module

public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds

/-!
# Proofs: the registry grows by a bounded number of validators per epoch along a run

Through Electra each deposit of a block adds at most one validator.

From Electra the end of an epoch adds at most `maxPendingDepositsPerEpoch` validators.

The upgrade to Izar can add one validator for each deposit left in the Heze queue.

`Run.leftovers` counts these validators, and is zero on a run that does not cross into Izar.

Nothing else appends to the registry, and every other upgrade keeps its size.

`Run.validators_size_le` bounds the growth of any run from all three.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The validators that the upgrades of a step add, one for each deposit that Izar takes over.

It is zero for a block, and for a slot with no upgrade to Izar (`Step.leftovers_eq_zero`). -/
def Step.leftovers {x y : ForkedBeaconState preset} : Step config checks x y → Nat
  | .slot _ =>
    match advanceSlot config checks x.state with
    | .ok advanced => y.state.validators.data.size - advanced.validators.data.size
    | .error _ => 0
  | .block .. => 0

/-- The validators that the upgrades of a run add. -/
def Run.leftovers {x y : ForkedBeaconState preset} : Run config checks x y → Nat
  | .nil => 0
  | .snoc pre step => pre.leftovers + step.leftovers

/-- A step that does not cross into Izar adds no validator at an upgrade. -/
theorem Step.leftovers_eq_zero {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (within : PqUncrossed x.fork y.fork) : step.leftovers = 0 := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    have size := processUpgrades_validators_size upgraded within
    simp only [Step.leftovers, advancedOk]
    dsimp only at size
    omega
  | block => rfl

/-- A run that does not cross into Izar adds no validator at an upgrade. -/
theorem Run.leftovers_eq_zero {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (within : PqUncrossed x.fork y.fork) : run.leftovers = 0 := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    simp only [Run.leftovers, ih (within.prefix step.chainStep.fork_le),
      step.leftovers_eq_zero (within.suffix (fork_le_of_chainSteps pre.chainSteps))]

/-- A slot with its upgrades adds at most one epoch of pending deposits per epoch it crosses.

Its upgrades add the validators of the leftover deposits.

It does not move the current epoch back. -/
theorem advanceSlotAcross_validators_size_le {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) :
    (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      y.state.validators.data.size ≤
        x.state.validators.data.size + (Step.slot ok).leftovers +
          ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
            maxPendingDepositsPerEpoch preset := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have added : (Step.slot ok).leftovers =
      y.state.validators.data.size - advanced.validators.data.size := by
    simp only [Step.leftovers, advancedOk]
  have epoch : getCurrentEpoch y.state = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [processUpgrades_slot upgraded]
  have grow := advanceSlot_validators_size_le advancedOk
  have later : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch advanced).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlot_slot advancedOk]
    exact Nat.div_le_div_right (Nat.le_succ _)
  rw [epoch, added]
  exact ⟨later, by omega⟩

/-- A block step adds at most `MAX_DEPOSITS` validators.

A slot step adds at most an epoch of pending deposits for each epoch it crosses.

It also adds the validators of the leftover deposits.

It does not move the current epoch back. -/
theorem Step.validators_size_le {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      y.state.validators.data.size ≤ x.state.validators.data.size + step.leftovers +
        preset.MAX_DEPOSITS.toNat * (Run.nil.snoc step).blockCount +
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
          maxPendingDepositsPerEpoch preset := by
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
    exact ⟨Nat.le_refl _, by
      dsimp only [ApplySignedBlockRun.result, Step.leftovers] at grow ⊢
      omega⟩

/-- Along a run the registry grows by at most `MAX_DEPOSITS` for each block.

It grows by at most `maxPendingDepositsPerEpoch` more for each epoch it crosses.

The upgrade to Izar adds the validators of the leftover deposits. -/
theorem Run.validators_size_le_blocks {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      y.state.validators.data.size ≤ x.state.validators.data.size + run.leftovers +
        preset.MAX_DEPOSITS.toNat * run.blockCount +
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
          maxPendingDepositsPerEpoch preset := by
  induction run with
  | nil => simp [Run.blockCount, Run.leftovers]
  | @snoc middle last pre step ih =>
    obtain ⟨early, before⟩ := ih
    obtain ⟨late, after⟩ := step.validators_size_le
    have count : (pre.snoc step).blockCount = pre.blockCount + (Run.nil.snoc step).blockCount := by
      cases step <;> simp [Run.blockCount]
    have split : ((getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat) *
        maxPendingDepositsPerEpoch preset =
        ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) *
          maxPendingDepositsPerEpoch preset +
        ((getCurrentEpoch last.state).toNat - (getCurrentEpoch middle.state).toNat) *
          maxPendingDepositsPerEpoch preset := by
      rw [← Nat.add_mul]
      congr 1
      omega
    refine ⟨early.trans late, ?_⟩
    rw [count, Nat.mul_add, split, Run.leftovers]
    omega

/-- Along a run the registry grows by at most `MAX_DEPOSITS · SLOTS_PER_EPOCH` per epoch it touches.

It grows by at most `maxPendingDepositsPerEpoch` more for each epoch it crosses.

It grows by `run.leftovers` at the upgrade to Izar.

A run inside one epoch touches it, since its blocks can still add validators.

This holds from any state and across every upgrade. -/
theorem Run.validators_size_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    -- The registry of `y` is at most that of `x` plus the growth below.
    y.state.validators.data.size ≤ x.state.validators.data.size +
      -- The blocks add at most `MAX_DEPOSITS` for each slot of each epoch that the run touches.
      preset.MAX_DEPOSITS.toNat *
        (((getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch x.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat) +
      -- The epochs add at most the pending-deposits limit for each epoch that the run crosses.
      maxPendingDepositsPerEpoch preset *
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) +
      -- The upgrade to Izar adds the validators of the leftover deposits.
      run.leftovers := by
  obtain ⟨-, grow⟩ := run.validators_size_le_blocks
  have blocks := Nat.mul_le_mul_left preset.MAX_DEPOSITS.toNat
    (run.blockCount_le_epochs positive)
  rw [Nat.mul_comm (maxPendingDepositsPerEpoch preset)]
  omega

end EthLib.Consensus
