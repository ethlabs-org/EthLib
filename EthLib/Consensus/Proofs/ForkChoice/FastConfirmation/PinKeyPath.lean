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

A core update reads the effective balances after its slot step, so its price is on that path.

The per-end bounds are `pinEndRise_le_keptRise` and `pinEndFall_le_falls`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A key's rise at a slot step that ends an epoch; any other step adds `0`. -/
def _root_.EthLib.Consensus.Step.keyEndRise (i : ℕ) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if getCurrentEpoch before.state < getCurrentEpoch after.state then
      effectiveAt after i - effectiveAt before i
    else 0
  | _, _, .block (fork := _fork) .. => 0

/-- A key's fall at a slot step that ends an epoch; any other step adds `0`. -/
def _root_.EthLib.Consensus.Step.keyEndFall (i : ℕ) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if getCurrentEpoch before.state < getCurrentEpoch after.state then
      effectiveAt before i - effectiveAt after i
    else 0
  | _, _, .block (fork := _fork) .. => 0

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

/-! ## The price of a key at a core update -/

/-- The stages from the effective-balance update on keep the validators. -/
private theorem validators_of_late {stages : List EpochStage}
    (late : ∀ k ∈ stages, k ∈ EpochStage.stagesAfter .effectiveBalances)
    {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    t.validators = s.validators := by
  refine EpochTrace.transport
    (R := fun a b : BeaconState preset fork => b.validators = a.validators)
    (fun _ => rfl) (fun one two => two.trans one) ?_ trace
  intro k member a b computed
  have edge := EpochStage.action_cases.mp computed
  have inLate := late k member
  cases k
  case rewards | registry | slashings | pendingDeposits | pendingConsolidations
    | effectiveBalances => exact absurd inLate (by decide)
  all_goals exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).1

/-- An update of a run reads the effective balances of the state after its slot step.

The run is the slot step from `mid` between a run to `mid` and a run from the step's output.

The attesting-set update runs after the effective-balance update of that slot's epoch step.

The stages from there to the step's output keep the validators. -/
theorem Run.UpdateAt.validators_eq {first last : ForkedBeaconState preset}
    {run : Run config checks first last} {mid update : BeaconState preset fork}
    (input : Run.UpdateAt run mid update) :
    ∃ (after : BeaconState preset fork)
      (computed : advanceSlotAcross config checks ⟨fork, mid⟩ = .ok ⟨fork, after⟩)
      (pre : Run config checks first ⟨fork, mid⟩) (post : Run config checks ⟨fork, after⟩ last),
      run = (pre.snoc (Step.slot computed)).append post ∧ after.validators = update.validators := by
  obtain ⟨slotRun, next, computed, contains, -, epochOk, head, updated⟩ := input
  obtain ⟨pre, post, split⟩ := Run.contains_split run (Step.slot computed) contains
  obtain ⟨before, next', head', updated', tail⟩ := processEpoch_cut .attestingSetUpdate epochOk
  have sameInput : update = before := by
    have := (EpochTrace.run_ok_iff.mpr head).symm.trans (EpochTrace.run_ok_iff.mpr head')
    exact Except.ok.inj this
  subst sameInput
  have sameNext : next = next' := Except.ok.inj (updated.symm.trans updated')
  subst sameNext
  refine ⟨slotRun.result, computed, pre, post, split, ?_⟩
  have kept : slotRun.epoched.validators = update.validators :=
    validators_of_late (stages := .attestingSetUpdate :: EpochStage.stagesAfter .attestingSetUpdate)
      (by decide) (.cons updated tail)
  exact kept

/-- A run's end rises add over its two parts. -/
theorem _root_.EthLib.Consensus.Run.keyEndRise_append {x y z : ForkedBeaconState preset}
    (pre : Run config checks x y) (post : Run config checks y z) (i : ℕ) :
    (pre.append post).keyEndRise i = pre.keyEndRise i + post.keyEndRise i := by
  induction post with
  | nil => simp only [Run.append, Run.keyEndRise, Nat.add_zero]
  | snoc _ step ih => simp only [Run.append, Run.keyEndRise, ih, Nat.add_assoc]

/-- A run's end falls add over its two parts. -/
theorem _root_.EthLib.Consensus.Run.keyEndFall_append {x y z : ForkedBeaconState preset}
    (pre : Run config checks x y) (post : Run config checks y z) (i : ℕ) :
    (pre.append post).keyEndFall i = pre.keyEndFall i + post.keyEndFall i := by
  induction post with
  | nil => simp only [Run.append, Run.keyEndFall, Nat.add_zero]
  | snoc _ step ih => simp only [Run.append, Run.keyEndFall, ih, Nat.add_assoc]

/-- A run's end rises are at least those of its first part. -/
theorem _root_.EthLib.Consensus.Run.keyEndRise_le_append {x y z : ForkedBeaconState preset}
    (pre : Run config checks x y) (post : Run config checks y z) (i : ℕ) :
    pre.keyEndRise i ≤ (pre.append post).keyEndRise i := by
  rw [Run.keyEndRise_append]; exact Nat.le_add_right _ _

/-- A run's end falls are at least those of its first part. -/
theorem _root_.EthLib.Consensus.Run.keyEndFall_le_append {x y z : ForkedBeaconState preset}
    (pre : Run config checks x y) (post : Run config checks y z) (i : ℕ) :
    pre.keyEndFall i ≤ (pre.append post).keyEndFall i := by
  rw [Run.keyEndFall_append]; exact Nat.le_add_right _ _

/-- From PQ, an update's price of a key is the split's, moved by the run's ends up to the update.

The update reads the effective balances after its slot step, the step from `mid` to `after`.

So the run's part up to that step, `toAfter`, gives the move.

Its end rises and falls are at most the run's (`Run.keyEndRise_le_append`). -/
theorem Run.UpdateAt.balanceAt_sub_eq (pq : .pq ≤ fork) {split : BeaconState preset fork}
    {last : ForkedBeaconState preset} {run : Run config checks ⟨fork, split⟩ last}
    {mid update : BeaconState preset fork} (input : Run.UpdateAt run mid update) :
    ∃ (after : BeaconState preset fork) (toAfter : Run config checks ⟨fork, split⟩ ⟨fork, after⟩)
      (post : Run config checks ⟨fork, after⟩ last), run = toAfter.append post ∧
      (∃ (computed : advanceSlotAcross config checks ⟨fork, mid⟩ = .ok ⟨fork, after⟩)
        (pre : Run config checks ⟨fork, split⟩ ⟨fork, mid⟩),
        toAfter = pre.snoc (Step.slot computed)) ∧
      ∀ i, (balanceAt update i : ℤ) - balanceAt split i =
        toAfter.keyEndRise i - toAfter.keyEndFall i := by
  obtain ⟨after, computed, pre, post, split', kept⟩ := input.validators_eq
  refine ⟨after, pre.snoc (Step.slot computed), post, split', ⟨computed, pre, rfl⟩, fun i => ?_⟩
  have path := (pre.snoc (Step.slot computed)).effectiveAt_sub_eq_keyEnd pq i
  simp only [effectiveAt] at path
  simpa only [balanceAt, kept] using path

end EthLib.Consensus.Models.Network
