module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveWindow
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits
import all EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing

/-!
# What slashings take from one validator in the window

A validator that `fin` does not show as slashed can pay one initial penalty.

Its delayed penalty comes after the window.

A validator that `fin` shows as slashed can pay only the delayed penalty, at one epoch end.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety StakeFall Models.Network Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- What the slashings of a step take is what its slashing events take. -/
private theorem stepDebit_le (i : ℕ) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {events : List (BalanceEvent preset)}
    (eventsOk : step.balanceEvents = .ok events) :
    stepDebit i step ≤ slashingFalls i events := by
  have same : stepEvents step = events := by simp [stepEvents, eventsOk]
  refine (Nat.min_le_left _ _).trans (le_of_eq ?_)
  rw [same]
  clear same eventsOk
  induction events with
  | nil => rfl
  | cons e rest ih =>
    by_cases slashing : e.source = .slashings
    · simp only [charged, slashingFalls, List.filter_cons, slashing, decide_true, ↓reduceIte,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp [partialPaid, slashing]
    · simp only [charged, slashingFalls, List.filter_cons, slashing, decide_false,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

/-- Without a debit there is no fine. -/
theorem stepFine_eq_zero {i : ℕ} {x y : ForkedBeaconState preset} {step : Step config checks x y}
    (none : stepDebit i step = 0) : stepFine i step = 0 := by
  simp [stepFine, none]

/-- A block takes an initial penalty from a validator only if it slashes it. -/
private theorem block_debit {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {f : Fork} {s t : BeaconState preset f} (history : Run config checks g ⟨f, s⟩)
    {engine : ExecutionEngine preset f} {signed : SignedBeaconBlock preset f}
    {due : upgradeDue config ⟨f, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t} (pq : .pq ≤ f)
    (caps : CapOrder preset)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {i c : ℕ} (small : i < 2 ^ 64) (charge : effectiveAt ⟨f, s⟩ i /
      (parameters preset .pq).MIN_SLASHING_PENALTY_QUOTIENT.toNat ≤ c) :
    stepDebit i (Step.block (checks := checks) engine signed due ok) ≤
      if (slashedFlagAt s i).getD false = false ∧ (slashedFlagAt t i).getD false = true
        then c else 0 := by
  obtain rfl := fork_eq_pq_of_le pq
  obtain ⟨events, eventsOk⟩ :=
    (Step.block engine signed due ok : Step config checks _ _).balanceEvents_ok_any_fork
  have sites := (Run.whistleblower_sites genesis history (Run.nil.snoc (Step.block engine signed due
    ok)) pq caps (fun _ => order) (high := (getCurrentEpoch s).toNat) (events := events) (by
      simp [Run.balanceEvents, eventsOk, bind, Except.bind, pure, Except.pure])).2 i
  have falls := block_slashingFalls_le pq (history.invariant genesis.invariant) eventsOk small
    charge
  refine (stepDebit_le i _ eventsOk).trans (falls.trans ?_)
  have count : events.countP (newlySlashedBy i) ≤
      if (slashedFlagAt s i).getD false = false ∧ (slashedFlagAt t i).getD false = true
        then 1 else 0 := by
    refine sites.trans ?_
    split <;> split <;> simp_all [slashedFlagAt]
  by_cases marks : (slashedFlagAt s i).getD false = false ∧ (slashedFlagAt t i).getD false = true
  · rw [ite_eq_left marks] at count ⊢
    exact (Nat.mul_le_mul_right c count).trans (le_of_eq (Nat.one_mul c))
  · rw [ite_eq_right marks] at count ⊢
    rw [Nat.le_zero.mp count, Nat.zero_mul]

/-- A slot takes a delayed penalty only at the epoch that the validator's withdrawal fixes. -/
private theorem slot_debit {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (ok : advanceSlotAcross config checks x = .ok y)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) {i : ℕ}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) {v : Validator}
    (found : x.state.validators.data[i]? = some v)
    (debit : stepDebit i (Step.slot (checks := checks) ok) ≠ 0) :
    SlashingPenaltyDue preset (getCurrentEpoch x.state) v ∧
      (getCurrentEpoch y.state).toNat = (getCurrentEpoch x.state).toNat + 1 := by
  obtain ⟨events, eventsOk⟩ :=
    (Step.slot ok : Step config checks x y).balanceEvents_ok_any_fork
  have positive : slashingFalls i events ≠ 0 := fun none =>
    debit (Nat.le_zero.mp (none ▸ stepDebit_le i _ eventsOk))
  have electra : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
  have next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch x.state).toNat + 1 := by
    rcases slot_events_pq ok pq eventsOk with rfl | ⟨-, -, -, -, -, next⟩
    · exact absurd rfl positive
    · exact next.symm
  refine ⟨?_, next⟩
  by_contra quiet
  apply positive
  rcases slot_events_pq_before ok pq eventsOk with rfl | ⟨cached, middle, cachedOk, replayOk,
    beforeOk⟩
  · rfl
  obtain ⟨reset, deposited, epoch, -, -, split⟩ := funding_epoch_site beforeOk replayOk
  have recordedSources := replayRewards_sources (by simp) epoch.replay
  -- The epoch's stages before the slashings keep the slot.
  have fixed : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry] cached epoch.registered :=
    .cons (EpochStage.action_cases.mpr epoch.justifiedOk) <|
      .cons (EpochStage.action_cases.mpr epoch.scoredOk) <|
      .cons (EpochStage.action_cases.mpr epoch.rewardedOk) <|
      .cons (EpochStage.action_cases.mpr epoch.registeredOk) .nil
  have slot : epoch.registered.slot = cached.slot := by
    refine fixed.transport (fun a b => b.slot = a.slot) (fun _ => rfl)
      (fun {a b c} (one : b.slot = a.slot) (two : c.slot = b.slot) => two.trans one) ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2
    · exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2
    · exact (frame_processRewardsAndPenalties edge).slot
    · exact (frame_processRegistryUpdates edge).slot
  have cachedSlot : cached.slot = x.state.slot := (frame_processSlot cachedOk).slot
  have cacheStep : CapStep config x.state cached := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact CapStep.data
  have span := cacheStep.trans (CapStep.epochTrace fixed)
  have epochEq : getCurrentEpoch epoch.registered = getCurrentEpoch x.state := by
    simp only [getCurrentEpoch, slot, cachedSlot]
  have notDue : ∀ w, epoch.registered.validators.data[i]? = some w →
      ¬ SlashingPenaltyDue preset (getCurrentEpoch epoch.registered) w := by
    intro w foundW due
    rw [epochEq] at due
    cases flag : v.slashed
    · -- A validator slashed by these stages can withdraw only a slashings vector later.
      have lower := ((span.withdrawal i v w found foundW).2 delay flag due.1).2
      refine not_due_of_withdrawable lower ?_ due
      rw [UInt64.toNat_div, show (2 : UInt64).toNat = 2 from rfl]
      omega
    · have assigned := run_slashed_exit_assigned history genesis caps delay i v found flag
      have same := ((span.withdrawal i v w found foundW).1 flag assigned).2.2
      exact quiet ⟨flag, due.2.trans same⟩
  have kept := processSlashings_keeps_of_not_due electra epoch.slashedOk i notDue
  rw [split]
  simp only [slashingFalls, List.filter_append, List.map_append, List.sum_append]
  have recordedZero : ((epoch.recorded.filter fun e => e.source = .slashings).map
      (StakeFall.penaltyFall i)).sum = 0 := by
    rw [List.filter_eq_nil_iff.mpr fun e member same => by
      rcases recordedSources e member with s | s | s <;> simp_all]
    rfl
  rw [recordedZero]
  split <;> simp [StakeFall.penaltyFall, kept]

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- A slashed flag stays set along a run. -/
theorem flag_kept {x y : ForkedBeaconState preset} (run : Run config checks x y) {i : ℕ}
    (flag : (slashedFlagAt x.state i).getD false = true) :
    (slashedFlagAt y.state i).getD false = true := by
  cases found : x.state.validators.data[i]? with
  | none => simp [slashedFlagAt, found] at flag
  | some v =>
    obtain ⟨w, read, marked⟩ := run.slashedPersistence i v found
      (by simpa [slashedFlagAt, found] using flag)
    simp [slashedFlagAt, read, marked]

/-- An amount that only the first setting of a flag adds is counted once. -/
private theorem flag_step {F G : Bool} {a b c : ℕ} (before : a ≤ if F = true then c else 0)
    (keeps : F = true → G = true) (one : b ≤ if F = false ∧ G = true then c else 0) :
    a + b ≤ if G = true then c else 0 := by
  cases F <;> cases G <;> simp_all

/-- **A validator that `fin` shows unslashed pays at most one initial penalty in the window.**

It pays nothing if the last state still shows it unslashed. -/
theorem debit_unslashed (setup : Setup history state) {y : ForkedBeaconState preset}
    -- A run from `fin` ends at `y`.
    (run : Run config checks ⟨.pq, fin⟩ y)
    -- It ends at most one epoch after the call's.
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch state).toNat + 1) {i : ℕ}
    -- `fin` shows the validator unslashed.
    {v : Validator} (found : fin.validators.data[i]? = some v) (clean : v.slashed = false) :
    -- The debits are within one initial penalty.
    runSum (stepDebit i) run ≤ (if (slashedFlagAt y.state i).getD false = true then
        capAt ⟨.pq, fin⟩ i / (parameters preset .pq).MIN_SLASHING_PENALTY_QUOTIENT.toNat
      else 0) ∧
      -- The rounding that they cause is within one increment and one band.
      runSum (stepFine i) run ≤ if (slashedFlagAt y.state i).getD false = true then
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand else 0 := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have small : i < 2 ^ 64 := Nat.lt_of_lt_of_le inside (setup.indexable .nil)
  have vector := setup.vectorReach
  have delay := setup.delay
  induction run with
  | nil => simp [runSum]
  | @snoc m z pre step ih =>
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    obtain ⟨debits, fines⟩ := ih (by omega)
    have persists := flag_kept (i := i) (Run.nil.snoc step)
    simp only [runSum]
    cases step with
    | slot ok =>
      suffices none : stepDebit i (Step.slot (checks := checks) ok) = 0 from
        ⟨flag_step debits persists (none.le.trans (Nat.zero_le _)),
          flag_step fines persists ((stepFine_eq_zero none).le.trans (Nat.zero_le _))⟩
      by_contra debit
      obtain ⟨events, eventsOk⟩ :=
        (Step.slot ok : Step config checks m z).balanceEvents_ok_any_fork
      have next : (getCurrentEpoch m.state).toNat + 1 = (getCurrentEpoch z.state).toNat := by
        rcases slot_events_pq ok (Setup.pq pre) eventsOk with rfl | ⟨-, -, -, -, -, next⟩
        · exact absurd (Nat.le_zero.mp (stepDebit_le i _ eventsOk)) debit
        · exact next
      have zero := slot_slashingFalls_zero pre ok (Nat.le_refl _) setup.caps (by omega) eventsOk
        found clean (by
          rw [UInt64.toNat_div, show (2 : UInt64).toNat = 2 from rfl]
          dsimp only
          omega)
      exact debit (Nat.le_zero.mp (zero ▸ stepDebit_le i _ eventsOk))
    | @block f s t engine signed due ok =>
      have one := block_debit setup.genesis (history.append pre) (Setup.pq pre) setup.caps
        setup.order small (engine := engine) (signed := signed) (due := due) (ok := ok)
        (Nat.div_le_div_right (setup.effective_le_cap pre inside))
      refine ⟨flag_step debits persists one, flag_step fines persists ?_⟩
      unfold stepFine
      split at one
      · rename_i marks
        rw [ite_eq_left marks]
        split <;> omega
      · rw [Nat.le_zero.mp one]
        simp

/-- **A validator that `fin` shows slashed pays at most its stored maximum, fine included.**

It pays only at the epoch end that its withdrawal fixes, and only if the run crosses that end. -/
theorem debit_slashed (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) {i : ℕ} {v : Validator}
    (found : fin.validators.data[i]? = some v) (slashed : v.slashed = true) :
    runSum (stepDebit i) run + runSum (stepFine i) run ≤
      if (getCurrentEpoch fin).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ≤
          v.withdrawableEpoch.toNat ∧
        v.withdrawableEpoch.toNat <
          (getCurrentEpoch y.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 then
        capAt ⟨.pq, fin⟩ i else 0 := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have small : i < 2 ^ 64 := Nat.lt_of_lt_of_le inside (setup.indexable .nil)
  have vector := setup.vector
  have delay := setup.delay
  have assigned := run_slashed_exit_assigned history setup.genesis setup.caps (by omega) i v found
    slashed
  induction run with
  | nil => simp [runSum]
  | @snoc m z pre step ih =>
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have fm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    dsimp only at fm
    simp only [runSum]
    by_cases none : stepDebit i step = 0
    · rw [none, stepFine_eq_zero none]
      refine ih.trans ?_
      split <;> split <;> omega
    obtain ⟨w, read, marked⟩ := pre.slashedPersistence i v found slashed
    have marked' : (slashedFlagAt m.state i).getD false = true := by
      simp [slashedFlagAt, read, marked]
    cases step with
    | @block f s t engine signed due ok =>
      have one := block_debit setup.genesis (history.append pre) (Setup.pq pre) setup.caps
        setup.order small (engine := engine) (signed := signed) (due := due) (ok := ok) (c := _)
        le_rfl
      rw [ite_eq_right (by simp_all)] at one
      exact absurd (Nat.le_zero.mp one) none
    | slot ok =>
      obtain ⟨due, next⟩ := slot_debit setup.genesis (history.append pre) ok (Setup.pq pre)
        setup.caps (by omega) vector read none
      have same := (pre.slashed_withdrawable_eq_of_assigned setup.caps i v w found read slashed
        assigned).2
      -- The end is the one at which the penalty is due, so no earlier end took it.
      have dueNat : (getCurrentEpoch m.state).toNat +
          preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 = v.withdrawableEpoch.toNat := by
        have twice := PinBranchDrift.epoch_twice_lt setup.twoSlots m.state
        have bounded := preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat_lt
        rw [← same, ← due.2, UInt64.toNat_add, UInt64.toNat_div,
          show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right (by omega)] at ih
      rw [ite_eq_left (by omega)]
      have capped : stepDebit i (Step.slot (checks := checks) ok) ≤ capAt ⟨.pq, fin⟩ i := by
        rw [← pre.capAt_eq_of_izar (show Fork.izar ≤ Fork.pq by decide) inside]
        exact Nat.min_le_right _ _
      have fine : stepDebit i (Step.slot (checks := checks) ok) +
          stepFine i (Step.slot (checks := checks) ok) ≤ capAt ⟨.pq, fin⟩ i := by
        unfold stepFine
        rw [pre.capAt_eq_of_izar (show Fork.izar ≤ Fork.pq by decide) inside]
        split <;> omega
      omega

end EthLib.Consensus.PinMove
