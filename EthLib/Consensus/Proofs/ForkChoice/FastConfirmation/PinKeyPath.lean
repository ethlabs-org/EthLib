module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift

/-!
# One key's path along a run from PQ: its effective balance moves only at epoch ends

From PQ a key's effective balance changes only at the slot step that ends an epoch.

So along a run its rise is at most the sum of its rises at the run's epoch ends, and so is its fall.

The pin's producers weigh each end's rises and falls per key and per end.

At depth 4 or less the weights are the joint ones of `PinJointCoefficients.lean`.

Past depth 4 they are those of `PinDeepGeneric.lean`.

This file states the path at any depth.

The per-end bounds are `pinEndRise_le_keptRise` and `pinEndFall_le_falls`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A key's rise at a slot step that ends an epoch; any other step adds `0`. -/
def _root_.EthLib.Consensus.Step.keyEndRise (i : ℕ) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if getCurrentEpoch before.state < getCurrentEpoch after.state then
      effectiveAt after i - effectiveAt before i
    else 0
  | _, _, .block .. => 0

/-- A key's fall at a slot step that ends an epoch; any other step adds `0`. -/
def _root_.EthLib.Consensus.Step.keyEndFall (i : ℕ) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if getCurrentEpoch before.state < getCurrentEpoch after.state then
      effectiveAt before i - effectiveAt after i
    else 0
  | _, _, .block .. => 0

/-- A key's rises at each epoch end that a run crosses, summed. -/
def _root_.EthLib.Consensus.Run.keyEndRise (i : ℕ) :
    {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => pre.keyEndRise i + step.keyEndRise i

/-- A key's falls at each epoch end that a run crosses, summed. -/
def _root_.EthLib.Consensus.Run.keyEndFall (i : ℕ) :
    {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => pre.keyEndFall i + step.keyEndFall i

/-- From PQ, one step moves a key's effective balance by its end rise less its end fall. -/
private theorem step_keyEnd {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (pq : .pq ≤ x.fork) (i : ℕ) :
    (effectiveAt y i : ℤ) - effectiveAt x i = step.keyEndRise i - step.keyEndFall i := by
  by_cases cross : getCurrentEpoch x.state < getCurrentEpoch y.state
  · obtain ⟨_, rfl⟩ := step.eq_slot_of_crossing cross
    simp only [Step.keyEndRise, Step.keyEndFall, cross, ↓reduceIte]
    omega
  · have le := currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps
    have same : getCurrentEpoch y.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp cross) le
    have kept := PinBranchDrift.effectiveAt_of_same_epoch (Run.nil.snoc step) pq same i
    have zeroR : step.keyEndRise i = 0 := by cases step <;> simp [Step.keyEndRise, cross]
    have zeroF : step.keyEndFall i = 0 := by cases step <;> simp [Step.keyEndFall, cross]
    rw [kept, zeroR, zeroF]
    simp

/-- From PQ, a key's net move along a run is its end rises less its end falls. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_sub_eq_keyEnd {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (i : ℕ) :
    (effectiveAt y i : ℤ) - effectiveAt x i = run.keyEndRise i - run.keyEndFall i := by
  induction run with
  | nil => simp [Run.keyEndRise, Run.keyEndFall]
  | @snoc middle after pre step ih =>
    have middlePq : .pq ≤ middle.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have one := step_keyEnd step middlePq i
    simp only [Run.keyEndRise, Run.keyEndFall, Nat.cast_add]
    omega

/-- From PQ, a key rises along a run by at most its rises at the run's epoch ends. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_sub_le_keyEndRise {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (i : ℕ) :
    effectiveAt y i - effectiveAt x i ≤ run.keyEndRise i := by
  have net := run.effectiveAt_sub_eq_keyEnd pq i
  omega

/-- From PQ, a key falls along a run by at most its falls at the run's epoch ends. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_sub_le_keyEndFall {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (i : ℕ) :
    effectiveAt x i - effectiveAt y i ≤ run.keyEndFall i := by
  have net := run.effectiveAt_sub_eq_keyEnd pq i
  omega

end EthLib.Consensus.Models.Network
