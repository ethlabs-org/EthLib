module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveBand
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyPath
public import EthLib.Consensus.Proofs.StakeFall.RunPath
public import EthLib.Consensus.Proofs.StakeFall.Attribution
import EthLib.Consensus.Proofs.Transition.BranchLedger
import Batteries.Data.UInt
-- The private read of the effective balance that a slot step writes.
import all EthLib.Consensus.Proofs.StakeFall.RunPath

/-!
# The moves of one validator along a run

The recorded passes of each step move the balance of a validator.

Its own gains are the rewards for its votes at the end of an epoch.

Every other credit is shared: it could have gone to anyone.

Its own losses are its penalties at the end of an epoch and its partial withdrawals.

What a slashing takes is a debit.

`Run.movePath` puts these amounts on a path of `PinMoveBand`, one end for each epoch end.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The recorded passes of a step. -/
def stepEvents {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    List (BalanceEvent preset) :=
  match step.balanceEvents with
  | .ok events => events
  | .error _ => []

/-- What the end of an epoch pays validator `i` for its own votes. -/
def stepGain (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot _ => credits i ((stepEvents step).filter fun e => decide (e.source = .rewards))
  | .block .. => 0

/-- Every other credit of a step to validator `i`. -/
def stepShared (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot _ => credits i ((stepEvents step).filter fun e => decide (e.source ≠ .rewards))
  | .block .. => credits i (stepEvents step)

/-- What a step takes from validator `i` without a slashing. -/
def stepLoss (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  charged i ((stepEvents step).filter fun e => decide (e.source ≠ .slashings))

/-- What the slashings of a step take from validator `i`, at most its stored maximum. -/
def stepDebit (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  min (charged i ((stepEvents step).filter fun e => decide (e.source = .slashings))) (capAt x i)

/-- One upward band for a step with a shared credit to validator `i`. -/
def stepToll (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  if stepShared i step = 0 then 0 else preset.upwardBand

/-- One increment and one downward band for a step with a debit from validator `i`. -/
def stepFine (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  if stepDebit i step = 0 then 0
  else preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand

/-- An amount of each step, added up along a run. -/
def runSum (f : {x y : ForkedBeaconState preset} → Step config checks x y → ℕ)
    {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc pre step => runSum f pre + f step

/-- The credits of two halves of a list add up. -/
private theorem credits_filter (i : ℕ) (p : BalanceEvent preset → Prop) [DecidablePred p]
    (events : List (BalanceEvent preset)) :
    credits i (events.filter fun e => decide (p e)) +
      credits i (events.filter fun e => decide (¬ p e)) = credits i events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [credits, List.filter_cons, decide_not] at ih ⊢
    by_cases h : p e <;>
      simp only [h, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons] <;> omega

/-- The charges of two halves of a list add up. -/
private theorem charged_filter (i : ℕ) (p : BalanceEvent preset → Prop) [DecidablePred p]
    (events : List (BalanceEvent preset)) :
    charged i (events.filter fun e => decide (p e)) +
      charged i (events.filter fun e => decide (¬ p e)) = charged i events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [charged, List.filter_cons, decide_not] at ih ⊢
    by_cases h : p e <;>
      simp only [h, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons] <;> omega

/-- The credits of a step are its own gains and its shared credits. -/
theorem stepGain_add_stepShared (i : ℕ) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) :
    stepGain i step + stepShared i step = credits i (stepEvents step) := by
  cases step with
  | block => simp [stepGain, stepShared]
  | slot => exact credits_filter i (fun e => e.source = .rewards) _

/-- Up to the stored maximum, the charges of a step are its own losses and its debits. -/
theorem charged_le_stepLoss_add_stepDebit (i : ℕ) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) :
    min (charged i (stepEvents step)) (capAt x i) ≤ stepLoss i step + stepDebit i step := by
  have both : charged i ((stepEvents step).filter fun e => decide (e.source = .slashings)) +
      charged i ((stepEvents step).filter fun e => decide (e.source ≠ .slashings)) =
        charged i (stepEvents step) :=
    charged_filter i (fun e => e.source = .slashings) (stepEvents step)
  unfold stepLoss stepDebit
  omega

/-- One step moves a balance within its credits and its charges. -/
theorem step_balance {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (step : Step config checks x y) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (within : y.state.RegistryWithinLimit) {i : ℕ}
    (inside : i < x.state.validators.data.size)
    (unwithdrawn : ∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch y.state < w.exitEpoch)) :
    actualBalanceAt y i ≤ actualBalanceAt x i + stepGain i step + stepShared i step ∧
      min (actualBalanceAt x i) (capAt x i) ≤
        min (actualBalanceAt y i) (capAt x i) + stepLoss i step + stepDebit i step := by
  obtain ⟨events, eventsOk⟩ := step.balanceEvents_ok_any_fork
  have same : stepEvents step = events := by simp [stepEvents, eventsOk]
  have grows := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
  have replayed : (Run.nil.snoc step).balanceEvents (getCurrentEpoch y.state).toNat =
      .ok events := by
    have early : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat + 1 := by omega
    simp [Run.balanceEvents, early, eventsOk, bind, Except.bind, pure, Except.pure]
  have level := run_level (Run.nil.snoc step) pq (Nat.le_succ _) replayed i
  have floor := run_floor_of_withdrawable genesis history (Run.nil.snoc step) .nil pq caps within
    inside unwithdrawn (Nat.le_refl _) (Nat.le_succ _) replayed
  have cap := (Run.nil.snoc step).capAt_eq_of_izar (Nat.le_trans (by decide) pq) inside
  have gains := stepGain_add_stepShared i step
  have losses := charged_le_stepLoss_add_stepDebit i step
  rw [same] at gains losses
  rw [cap] at floor
  constructor <;> omega

/-- The path of a validator up to its last epoch end, and its moves since then. -/
def Followed {x y : ForkedBeaconState preset} (run : Run config checks x y) (i : ℕ) : Prop :=
  ∃ n b g l s q d t g' l' s' q' d' t',
    PinMoveBand.Path preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.upwardBand
      preset.downwardBand (capAt x i) (actualBalanceAt x i) (effectiveAt x i) n b
      (effectiveAt y i) g l s q d t (run.keyEndRise i) (run.keyEndFall i) ∧
    actualBalanceAt y i ≤ b + g' + s' ∧
    min b (capAt x i) ≤ min (actualBalanceAt y i) (capAt x i) + l' + d' ∧
    (s' = 0 ∨ preset.upwardBand ≤ q') ∧
    (d' = 0 ∨ preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand ≤ t') ∧
    n ≤ (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ∧
    g + g' = runSum (stepGain i) run ∧ l + l' = runSum (stepLoss i) run ∧
    s + s' = runSum (stepShared i) run ∧ q + q' = runSum (stepToll i) run ∧
    d + d' = runSum (stepDebit i) run ∧ t + t' = runSum (stepFine i) run

/-- **From PQ, a run puts the moves of each validator on a path.**

The validator is in the registry at the start, and it can't withdraw in full by the end. -/
theorem followed {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (within : y.state.RegistryWithinLimit) {i : ℕ}
    (inside : i < x.state.validators.data.size)
    (unwithdrawn : ∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch y.state < w.exitEpoch)) :
    Followed run i := by
  induction run with
  | nil =>
    exact ⟨0, actualBalanceAt x i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      by simpa only [Run.keyEndRise, Run.keyEndFall] using .start,
      by omega, by omega, .inl rfl, .inl rfl, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have izar : .izar ≤ x.fork := Nat.le_trans (by decide) pq
    have insideM := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    have insideZ := Nat.lt_of_lt_of_le insideM
      (registryGrows_of_chainSteps (Run.nil.snoc step).chainSteps)
    have reach := history.append pre
    have grows := currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps
    have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have growsNat := UInt64.le_iff_toNat_le.mp grows
    obtain ⟨n, b, g1, l1, s1, q1, d1, t1, g', l', s', q', d', t', path, up, low, tolls, fines,
      count, gains, losses, shares, tollSum, debits, fineSum⟩ := ih
        (Nat.le_trans (registryGrows_of_chainSteps (Run.nil.snoc step).chainSteps) within)
        fun w read => by
          obtain ⟨one, two⟩ := unwithdrawn_after (Run.nil.snoc step) forkM
            (reach.invariant genesis.invariant).exitsOrdered unwithdrawn read
          exact ⟨UInt64.lt_of_le_of_lt grows one, fun flag => UInt64.lt_of_le_of_lt grows (two flag)⟩
    have capM := pre.capAt_eq_of_izar izar inside
    obtain ⟨high, floor⟩ := step_balance genesis reach step forkM caps within insideM unwithdrawn
    rw [capM] at floor
    have tollOne : s' + stepShared i step = 0 ∨ preset.upwardBand ≤ q' + stepToll i step := by
      unfold stepToll
      split <;> omega
    have fineOne : d' + stepDebit i step = 0 ∨
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand ≤ t' + stepFine i step := by
      unfold stepFine
      split <;> omega
    simp only [Followed, runSum]
    by_cases crossing : ∃ ok : advanceSlotAcross config checks m = .ok z, step = .slot ok ∧
        getCurrentEpoch m.state < getCurrentEpoch z.state
    · -- The end of an epoch closes the moves since the last one.
      obtain ⟨ok, rfl, cross⟩ := crossing
      have crossNat := UInt64.lt_iff_toNat_lt.mp cross
      have capZ := (pre.snoc (Step.slot ok)).capAt_eq_of_izar izar inside
      have one : PinMoveBand.End preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.upwardBand
          preset.downwardBand (capAt x i) b (effectiveAt m i) (actualBalanceAt z i)
          (effectiveAt z i) (g' + stepGain i (Step.slot (checks := checks) ok))
          (l' + stepLoss i (Step.slot (checks := checks) ok))
          (s' + stepShared i (Step.slot (checks := checks) ok))
          (q' + stepToll i (Step.slot (checks := checks) ok))
          (d' + stepDebit i (Step.slot (checks := checks) ok))
          (t' + stepFine i (Step.slot (checks := checks) ok)) := by
        refine ⟨by omega, by omega, tollOne, fineOne, ?_⟩
        rcases slot_update forkM ok insideM with same | ⟨bal, e, c, r, balEq, eEq, cEq, rEq, scalar⟩
        · exact .inl same
        rcases updatedEffectiveBalance_split scalar with ⟨kept, -, -⟩ | ⟨moved, crossed⟩
        · exact .inl (by rw [rEq, eEq, kept])
        · refine .inr ⟨by rw [balEq, eEq]; exact crossed, ?_⟩
          rw [rEq, balEq, ← capZ, cEq, moved, UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
      have joined := path.next one
      exact ⟨n + 1, actualBalanceAt z i, _, _, _, _, _, _, 0, 0, 0, 0, 0, 0,
        by simpa only [Run.keyEndRise, Run.keyEndFall, Step.keyEndRise, Step.keyEndFall, cross,
          ↓reduceIte] using joined,
        by omega, by omega, .inl rfl, .inl rfl, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩
    · -- Any other step keeps the effective balance.
      have kept : effectiveAt z i = effectiveAt m i ∧
          step.keyEndRise i = 0 ∧ step.keyEndFall i = 0 := by
        cases step with
        | block engine signed due ok =>
          obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
          exact ⟨effectiveKept_processBlock blockRun.processedOk i insideM, rfl, rfl⟩
        | slot ok =>
          have stays : ¬ getCurrentEpoch m.state < getCurrentEpoch z.state :=
            fun cross => crossing ⟨ok, rfl, cross⟩
          have same : getCurrentEpoch z.state = getCurrentEpoch m.state :=
            UInt64.le_antisymm (UInt64.not_lt.mp stays) grows
          exact ⟨(Run.nil.snoc (Step.slot (checks := checks) ok)).effectiveKept_of_same_epoch same i
            insideM, by simp [Step.keyEndRise, stays], by simp [Step.keyEndFall, stays]⟩
      obtain ⟨effective, noRise, noFall⟩ := kept
      refine ⟨n, b, g1, l1, s1, q1, d1, t1, g' + stepGain i step, l' + stepLoss i step,
        s' + stepShared i step, q' + stepToll i step, d' + stepDebit i step, t' + stepFine i step,
        ?_, by omega, by omega, tollOne, fineOne, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩
      simpa only [Run.keyEndRise, Run.keyEndFall, noRise, noFall, effective, Nat.add_zero]
        using path

end EthLib.Consensus.PinMove
