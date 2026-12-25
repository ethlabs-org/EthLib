module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveBand
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyPath
public import EthLib.Consensus.Proofs.StakeFall.RunPath
public import EthLib.Consensus.Proofs.StakeFall.Attribution
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveFloor
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ActiveKeptPq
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

/-- Every other credit of a step to validator `i`. A block counts what the balance gains in all. -/
def stepShared (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot _ => credits i ((stepEvents step).filter fun e => decide (e.source ≠ .rewards))
  | .block .. => actualBalanceAt y i - actualBalanceAt x i

/-- What a step takes from validator `i` without a slashing. -/
def stepLoss (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  charged i ((stepEvents step).filter fun e => decide (e.source ≠ .slashings))

/-- What the slashings of a step take from validator `i`, at most its stored maximum. -/
def stepDebit (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  min (charged i ((stepEvents step).filter fun e => decide (e.source = .slashings))) (capAt x i)

/-- One upward band for a step with a shared credit to validator `i`. -/
def stepToll (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  if stepShared i step = 0 then 0 else preset.upwardBand

/-- One increment and one downward band for a step with a debit from validator `i`.

The debit and this fine are together at most the stored maximum. -/
def stepFine (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  if stepDebit i step = 0 then 0
  else min (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand)
    (capAt x i - stepDebit i step)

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

/-- The credits of a slot are its own gains and its shared credits. -/
theorem stepGain_add_stepShared (i : ℕ) {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) :
    stepGain i (Step.slot (checks := checks) ok) + stepShared i (Step.slot (checks := checks) ok) =
      credits i (stepEvents (Step.slot (checks := checks) ok)) :=
  credits_filter i (fun e => e.source = .rewards) _

/-- From PQ, a step raises a balance by at most its own gain and its shared credit. -/
theorem step_rise (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (pq : .pq ≤ x.fork) :
    actualBalanceAt y i ≤ actualBalanceAt x i + stepGain i step + stepShared i step := by
  cases step with
  | block => simp only [stepGain, stepShared]; omega
  | slot ok =>
    obtain ⟨events, eventsOk⟩ :=
      (Step.slot ok : Step config checks x y).balanceEvents_ok_any_fork
    have same : stepEvents (Step.slot (checks := checks) ok) = events := by
      simp [stepEvents, eventsOk]
    have level := slot_level ok pq i eventsOk
    have gains := stepGain_add_stepShared (checks := checks) i ok
    rw [same] at gains
    omega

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

/-- Validator `i` is active at an epoch that `x` fixes, at most the delay before epoch `last`.

So it cannot withdraw in full by then.

No late registration can take its balance either. -/
def Present (config : Config) (x : ForkedBeaconState preset) (i last : ℕ) : Prop :=
  (∃ t : Epoch, t ≤ activityFixedEpoch x.state ∧ isActiveAt x.state t i = true ∧
    last ≤ t.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
  ∀ v, x.state.validators.data[i]? = some v → Unclaimable v

/-- A present validator is active at the same epoch in each later state. -/
theorem Present.active {x : ForkedBeaconState preset} {i last : ℕ}
    (present : Present config x i last) (pq : .pq ≤ x.fork) :
    ∃ t : Epoch, last ≤ t.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      ∀ {m : ForkedBeaconState preset}, Run config checks x m →
        ∃ w, m.state.validators.data[i]? = some w ∧ w.activationEpoch ≤ t ∧ t < w.exitEpoch := by
  obtain ⟨⟨t, fixed, active, late⟩, -⟩ := present
  refine ⟨t, late, fun {m} run => ?_⟩
  have kept := activeKept_of_chainSteps_of_pq run.chainSteps (Nat.le_trans (by decide) pq)
  rw [← kept t fixed i] at active
  obtain ⟨w, found, live⟩ := isActiveAt_eq_true_iff.mp active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
  exact ⟨w, found, live⟩

/-- A present validator can't withdraw in full by the last epoch. -/
theorem Present.withdrawable {g x m : ForkedBeaconState preset} {i last : ℕ}
    (present : Present config x i last) (genesis : Genesis config checks g)
    (history : Run config checks g x) (run : Run config checks x m) (pq : .pq ≤ x.fork)
    (delays : config.UpgradeDelayFits)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (within : (getCurrentEpoch m.state).toNat ≤ last) :
    ∃ w, m.state.validators.data[i]? = some w ∧ getCurrentEpoch m.state < w.withdrawableEpoch := by
  obtain ⟨t, late, always⟩ := present.active (checks := checks) pq
  obtain ⟨w, found, -, before⟩ := always run
  refine ⟨w, found, UInt64.lt_iff_toNat_lt.mpr ?_⟩
  have beforeNat := UInt64.lt_iff_toNat_lt.mp before
  by_cases far : w.exitEpoch = FAR_FUTURE_EPOCH
  · have order := UInt64.le_iff_toNat_le.mp
      (((history.append run).invariant genesis.invariant).exitsOrdered w
        (Array.mem_of_getElem? found))
    have small := getCurrentEpoch_succ_lt_farFuture twoSlots m.state
    rw [far] at order
    omega
  · have delay := (history.append run).exit_withdrawable_delay_all genesis delays i w found far
    omega

/-- One step keeps the floor of a present validator, up to its charges. -/
theorem step_floor {g x m n : ForkedBeaconState preset} {i last : ℕ}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (run : Run config checks x m) (step : Step config checks m n) (pq : .pq ≤ x.fork)
    (delays : config.UpgradeDelayFits)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (present : Present config x i last)
    (reach : (getCurrentEpoch n.state).toNat ≤ last)
    (within : ¬ getCurrentEpoch m.state < getCurrentEpoch n.state →
      n.state.RegistryWithinLimit)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    min (actualBalanceAt m i) (capAt m i) ≤
      min (actualBalanceAt n i) (capAt n i) + charged i events := by
  have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)
  have toM : Run config checks g m := history.append run
  have holds := toM.invariant genesis.invariant
  have grows := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
  obtain ⟨val, found, later⟩ := present.withdrawable genesis history run pq delays
    twoSlots (by omega)
  obtain ⟨wn, foundN, laterN⟩ := present.withdrawable genesis history (run.snoc step) pq
    delays twoSlots reach
  obtain ⟨t, -, always⟩ := present.active (checks := checks) pq
  obtain ⟨vt, foundT, started, -⟩ := always run
  obtain rfl : val = vt := by rw [found, Option.some.injEq] at foundT; exact foundT
  cases step with
  | block engine signed due ok =>
    rename_i f s t'
    have fork : .pq ≤ f := forkM
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    have blockReplay := Step.balanceEvents_block_gloas (Nat.le_trans (by decide) fork) replayed
    have sameEpoch : getCurrentEpoch blockRun.result = getCurrentEpoch s := by
      simp only [getCurrentEpoch, (stepKeeps_processBlock processed).2.1]
    have small : (UInt64.ofNat i).toNat = i :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1
        holds.registryIndexable)
    have foundV : s.validators.data[(UInt64.ofNat i).toNat]? = some val := by
      rw [small]; exact found
    -- No late registration can take the validator at `x`, so none can take it later.
    obtain ⟨start, atStart, -⟩ := always .nil
    have unnamed := ((present.2 start atStart).of_run run (Nat.le_trans (by decide) pq) atStart
      found).unnamed (signed.message.body.parentExecutionRequests (Nat.le_trans (by decide) fork))
    have block := block_floor_of_later fork
      (within (by rw [sameEpoch]; exact UInt64.lt_irrefl _)) holds.exitsOrdered processed
      blockReplay foundV later (capAt ⟨f, s⟩ i) (by simp [capAt, found])
      (fun w read unset assigned => by
        rw [small] at read
        -- It is active in this epoch or in a later one, and the block keeps that.
        obtain ⟨wu, foundU, -, before⟩ := always (run.snoc (.block engine signed due ok))
        obtain rfl : w = wu := by rw [read, Option.some.injEq] at foundU; exact foundU
        by_cases early : getCurrentEpoch s ≤ t
        · exact UInt64.lt_of_le_of_lt early before
        · have fixed : getCurrentEpoch s ≤ activityFixedEpoch s := by
            rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
            have := (getCurrentEpoch s).toNat_lt
            omega
          have active : isActiveAt s (getCurrentEpoch s) i = true :=
            isActiveAt_eq_true_iff.mpr ⟨val, found, by
              simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨UInt64.le_trans started (UInt64.le_of_lt (UInt64.not_le.mp early)), ?_⟩
              rw [unset]
              have := getCurrentEpoch_succ_lt_farFuture twoSlots s
              exact UInt64.lt_iff_toNat_lt.mpr (by omega)⟩
          rw [← (stepKeeps_processBlock processed).2.2 _ fixed i] at active
          obtain ⟨u, foundU, live⟩ := isActiveAt_eq_true_iff.mp active
          obtain rfl : w = u := by
            exact Option.some.inj (read.symm.trans foundU)
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
          exact live.2) unnamed
    rw [small] at block
    exact block
  | slot ok =>
    have capLe := slot_cap_le forkM ok i
    obtain ⟨advanced, cached, crossings, advanceOk, upgraded, cachedOk, crossingOk, cases⟩ :=
      Step.balanceEvents_slot_any_fork ok replayed
    have lastIs := processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) forkM upgraded
    subst lastIs
    rcases cases with ⟨same, crossed⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, nextSlot, sum,
        slotEq, boundary, _⟩
    · -- A slot inside an epoch keeps the balances and records no charge.
      rw [crossed]
      have free : charged i crossings = 0 := charged_eq_zero fun e member => by
        have crossed := upgradeBalanceReplay_crossing crossingOk e member
        simp [crossed]
      have balance : actualBalanceAt ⟨m.fork, advanced⟩ i = actualBalanceAt m i := by
        obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
        simp only [actualBalanceAt, same]
      rw [free, balance]
      omega
    · -- The slot that ends an epoch keeps the floor up to its charges.
      have nextEpoch :
          (getCurrentEpoch advanced).toNat = (getCurrentEpoch m.state).toNat + 1 := by
        simp only [getCurrentEpoch_toNat, slotEq]
        exact next_of_boundary sum boundary
      have holdsN := (toM.snoc (.slot ok)).invariant genesis.invariant
      have floor := boundary_floor_of_withdrawable ok forkM nextEpoch replayed
        holdsN.exitsOrdered holdsN.balancesMatch found fun w read => by
          rw [foundN, Option.some.injEq] at read
          exact read ▸ laterN
      omega

/-- One step moves the balance of a present validator within its credits and its charges. -/
theorem step_balance {g x m n : ForkedBeaconState preset} {i last : ℕ}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (run : Run config checks x m) (step : Step config checks m n) (pq : .pq ≤ x.fork)
    (delays : config.UpgradeDelayFits)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (inside : i < x.state.validators.data.size)
    (present : Present config x i last) (reach : (getCurrentEpoch n.state).toNat ≤ last)
    (within : ¬ getCurrentEpoch m.state < getCurrentEpoch n.state →
      n.state.RegistryWithinLimit) :
    actualBalanceAt n i ≤ actualBalanceAt m i + stepGain i step + stepShared i step ∧
      min (actualBalanceAt m i) (capAt x i) ≤
        min (actualBalanceAt n i) (capAt x i) + stepLoss i step + stepDebit i step := by
  obtain ⟨events, eventsOk⟩ := step.balanceEvents_ok_any_fork
  have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)
  have izar : .izar ≤ x.fork := Nat.le_trans (by decide) pq
  have same : stepEvents step = events := by simp [stepEvents, eventsOk]
  have grows := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
  have replayed : (Run.nil.snoc step).balanceEvents (getCurrentEpoch n.state).toNat =
      .ok events := by
    have early : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch n.state).toNat + 1 := by omega
    simp [Run.balanceEvents, early, eventsOk, bind, Except.bind, pure, Except.pure]
  have level := run_level (Run.nil.snoc step) forkM (Nat.le_succ _) replayed i
  have floor := step_floor genesis history run step pq delays twoSlots present reach
    within eventsOk
  have losses := charged_le_stepLoss_add_stepDebit i step
  rw [run.capAt_eq_of_izar izar inside] at floor losses
  rw [(run.snoc step).capAt_eq_of_izar izar inside] at floor
  rw [same] at losses
  have rise := step_rise i step forkM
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
    (d' = 0 ∨ min (capAt x i)
      (d' + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand)) ≤ d' + t') ∧
    n ≤ (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ∧
    g + g' = runSum (stepGain i) run ∧ l + l' = runSum (stepLoss i) run ∧
    s + s' = runSum (stepShared i) run ∧ q + q' = runSum (stepToll i) run ∧
    d + d' = runSum (stepDebit i) run ∧ t + t' = runSum (stepFine i) run

/-- One more step keeps a validator on its path. -/
theorem Followed.step {g x m z : ForkedBeaconState preset} {i last : ℕ}
    {pre : Run config checks x m} (prior : Followed pre i) (genesis : Genesis config checks g)
    (history : Run config checks g x) (step : Step config checks m z) (pq : .pq ≤ x.fork)
    (delays : config.UpgradeDelayFits)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (inside : i < x.state.validators.data.size)
    (present : Present config x i last) (reach : (getCurrentEpoch z.state).toNat ≤ last)
    (within : ¬ getCurrentEpoch m.state < getCurrentEpoch z.state →
      z.state.RegistryWithinLimit) :
    Followed (pre.snoc step) i := by
  have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have izar : .izar ≤ x.fork := Nat.le_trans (by decide) pq
  have insideM := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
  have grows := currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps
  have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have growsNat := UInt64.le_iff_toNat_le.mp grows
  obtain ⟨n, b, g1, l1, s1, q1, d1, t1, g', l', s', q', d', t', path, up, low, tolls, fines,
    count, gains, losses, shares, tollSum, debits, fineSum⟩ := prior
  obtain ⟨high, floor⟩ := step_balance genesis history pre step pq delays twoSlots
    inside present reach within
  have tollOne : s' + stepShared i step = 0 ∨ preset.upwardBand ≤ q' + stepToll i step := by
    unfold stepToll
    split <;> omega
  have capped : stepDebit i step ≤ capAt x i := by
    rw [← pre.capAt_eq_of_izar izar inside]
    exact Nat.min_le_right _ _
  have fineOne : d' + stepDebit i step = 0 ∨ min (capAt x i) (d' + stepDebit i step +
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand)) ≤
        d' + stepDebit i step + (t' + stepFine i step) := by
    unfold stepFine
    rw [pre.capAt_eq_of_izar izar inside]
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

/-- **From PQ, a run puts the moves of a present validator on a path.** -/
theorem followed {g x y : ForkedBeaconState preset} {i last : ℕ}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (delays : config.UpgradeDelayFits)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (inside : i < x.state.validators.data.size)
    (present : Present config x i last) (reach : (getCurrentEpoch y.state).toNat ≤ last)
    (within : y.state.RegistryWithinLimit) : Followed run i := by
  induction run with
  | nil =>
    exact ⟨0, actualBalanceAt x i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      by simpa only [Run.keyEndRise, Run.keyEndFall] using .start,
      by omega, by omega, .inl rfl, .inl rfl, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @snoc m z pre step ih =>
    have grows := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    exact (ih (by omega)
      (Nat.le_trans (registryGrows_of_chainSteps (Run.nil.snoc step).chainSteps) within)).step
        genesis history step pq delays twoSlots inside present reach fun _ => within

end EthLib.Consensus.PinMove
