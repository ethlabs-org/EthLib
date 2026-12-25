module

public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.FfgStake
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Mutators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Proofs: what the slashings charge a slashed validator

A slashed validator has one due epoch: the epoch `a` with `a + V / 2 = w`.

Its charge is assessed there if processing reaches that epoch; nothing here says it does.

Here `V` is `EPOCHS_PER_SLASHINGS_VECTOR` and `w` its withdrawable epoch, which no step moves.

A slashing at epoch `s` with an exit epoch `s + d` sets `w = max(s + V, s + d + W)`.

Here `W` is `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`, and the validator had not started to exit.

The bucket of `s` is still in the vector at the charge exactly when `d + W + 1 ≤ V + V / 2`.

On mainnet that is `d ≤ 12,031`.

On minimal no delay `d ≥ 0` meets it, so a validator that has not started to exit is never retained.

A validator that had already exited before its slashing can still be retained there.

For such a validator, with `w₀` its earlier withdrawable epoch, the test is direct.

It is `max(w₀, s + V) < s + V + V / 2`.

From PQ the charge per increment is `min(3 S, T)` over `T` in increments, rounded down.

`S` is the sum of the vector and `T` the stake of the current attesting set, at least one increment.

With aligned effective balances the whole effective balance is charged exactly when `3 S ≥ T`.

Source: pq-orbit c9ff9d9a8.

There `slash_validator` is in gloas/beacon-chain.md, and `process_slashings` in electra.

`process_slashings_reset` is in phase0/beacon-chain.md.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Base.Fork}

/-! ## Charged once -/

/-- Two epochs at which the slashing penalty of one validator is due are the same epoch.

Adding `floor(EPOCHS_PER_SLASHINGS_VECTOR / 2)` is one-to-one on 64-bit epochs. -/
theorem slashingPenaltyDue_epoch_unique {e e' : Epoch} {v : Validator}
    (due : SlashingPenaltyDue preset e v) (due' : SlashingPenaltyDue preset e' v) : e = e' := by
  have same := due.2.trans due'.2.symm
  simpa using same

/-- A slashed validator with an assigned exit keeps its withdrawable epoch along a run.

The run may end inside the epoch transition of its last slot, as the slashings stage does.

So its penalty is due at a stage exactly when `e + floor(V / 2)` is that withdrawable epoch. -/
theorem Run.slashingPenaltyDue_iff_of_slashed {x outer : ForkedBeaconState preset}
    {c t : BeaconState preset outer.fork} {stages : List EpochStage}
    (run : Run config checks x outer) (caps : CapOrder preset)
    (cached : processSlot outer.state = .ok c)
    (trace : EpochTrace (EpochStage.action config checks) stages c t)
    (i : Nat) (v w : Validator)
    (before : x.state.validators.data[i]? = some v) (after : t.validators.data[i]? = some w)
    (slashed : v.slashed = true) (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    w.withdrawableEpoch = v.withdrawableEpoch ∧
      (SlashingPenaltyDue preset (getCurrentEpoch t) w ↔
        getCurrentEpoch t + preset.EPOCHS_PER_SLASHINGS_VECTOR / 2 = v.withdrawableEpoch) := by
  -- The cache step keeps the registry, the slot and the proposer lookahead.
  have cacheStep : CapStep config outer.state c := by
    obtain ⟨_, rfl⟩ := processSlot_ok cached
    exact CapStep.data
  have span :=
    (DateStep.run run caps).trans (cacheStep.trans (CapStep.epochTrace trace)).toDate
  obtain ⟨flag, -, same⟩ := (span.withdrawal i v w before after).1 slashed assigned
  refine ⟨same, ?_⟩
  unfold SlashingPenaltyDue
  rw [same, flag]
  simp

/-! ## The withdrawable epoch that a slashing sets -/

/-- The registry after a slashing is the registry with the slashed record written. -/
private theorem SlashValidatorRun.validators_marked {state : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (run : SlashValidatorRun config state index whistleblower) :
    run.result.validators = run.marked.validators := by
  rw [run.validators_result, increaseBalance_validators run.whistleblowerPaidOk,
    increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]

/-- The slashed record, read after a slashing. -/
private theorem SlashValidatorRun.getValidator_result {state : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (run : SlashValidatorRun config state index whistleblower) :
    getValidator run.result index = .ok { run.validator with
      slashed := true
      withdrawableEpoch := max run.validator.withdrawableEpoch run.withdrawable } := by
  rw [getValidator_of_validators_eq run.validators_marked]
  exact getValidator_setValidator_self run.markedOk

/-- A slashing of a validator that has not started to exit sets `w = max(s + V, x + W)`.

Here `s` is the epoch of the slashing and `x` the exit epoch that the exit queue gives.

The validator is marked slashed. -/
theorem slashValidator_withdrawableEpoch_of_fresh {state after : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex} {validator : Validator}
    -- The registry of `state` holds `validator` at `index`.
    (found : getValidator state index = .ok validator)
    -- The exit of that validator is not assigned.
    (fresh : validator.exitEpoch = FAR_FUTURE_EPOCH)
    -- Slashing the validator succeeds with `after`.
    (computed : slashValidator config state index whistleblower = .ok after) :
    -- The registry of `after` holds a slashed validator at `index`.
    ∃ slashed, getValidator after index = .ok slashed ∧ slashed.slashed = true ∧
      -- Its exit epoch is the one that the exit queue of `state` gives for its effective balance.
      (∃ queued, exitEpochAndUpdateChurnAtFork config state validator.effectiveBalance =
        .ok (queued, slashed.exitEpoch)) ∧
      -- Its withdrawable epoch is the later of the two epochs below.
      slashed.withdrawableEpoch.toNat =
        -- The first is the current epoch plus `EPOCHS_PER_SLASHINGS_VECTOR`.
        max ((getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
          -- The second is its exit epoch plus `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.
          (slashed.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  obtain ⟨read, readOk, ⟨started, -⟩ | ⟨-, queued, exitEpoch, withdrawableEpoch, queue, summed,
    set⟩⟩ := initiateValidatorExit_ok run.exitedOk
  · rw [found] at readOk
    cases readOk
    exact absurd fresh started
  rw [found] at readOk
  cases readOk
  -- The record read after the exit is the record with its exit written.
  have record : run.validator = { validator with exitEpoch, withdrawableEpoch } :=
    Except.ok.inj (run.validatorOk.symm.trans (getValidator_setValidator_self set))
  refine ⟨_, run.getValidator_result, rfl, ⟨queued, by rw [record]; exact queue⟩, ?_⟩
  show (max run.validator.withdrawableEpoch run.withdrawable).toNat =
    max _ (run.validator.exitEpoch.toNat + _)
  rw [record, UInt64.toNat_max, (addChecked_ok_iff.mp summed).2,
    (addChecked_ok_iff.mp run.withdrawableOk).2, Nat.max_comm]

/-- A slashed validator has a due epoch: `w - floor(V / 2)`, when `w ≥ floor(V / 2)`.

The subtraction then does not wrap. -/
theorem slashingPenaltyDue_at {v : Validator} (slashed : v.slashed = true)
    (large : (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ≤ v.withdrawableEpoch.toNat) :
    SlashingPenaltyDue preset (v.withdrawableEpoch - preset.EPOCHS_PER_SLASHINGS_VECTOR / 2) v ∧
      (v.withdrawableEpoch - preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat =
        v.withdrawableEpoch.toNat - preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 := by
  refine ⟨⟨slashed, UInt64.sub_add_cancel _ _⟩, ?_⟩
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr large), UInt64.toNat_div]
  rfl

/-- A slashing of a validator that has started to exit keeps its exit epoch.

It sets `w = max(s + V, w₀)`, where `w₀` is its withdrawable epoch before. -/
theorem slashValidator_withdrawableEpoch_of_exiting {state after : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator)
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (computed : slashValidator config state index whistleblower = .ok after) :
    ∃ slashed, getValidator after index = .ok slashed ∧ slashed.slashed = true ∧
      slashed.exitEpoch = validator.exitEpoch ∧
      slashed.withdrawableEpoch.toNat =
        max ((getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
          validator.withdrawableEpoch.toNat := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  obtain ⟨read, readOk, ⟨-, same⟩ | ⟨notStarted, -⟩⟩ := initiateValidatorExit_ok run.exitedOk
  · rw [found] at readOk
    cases readOk
    -- The exit had started, so the record read after it is the record before.
    have exitedRead := run.validatorOk
    rw [same, found] at exitedRead
    have record : run.validator = validator := (Except.ok.inj exitedRead).symm
    refine ⟨_, run.getValidator_result, rfl, by rw [record], ?_⟩
    show (max run.validator.withdrawableEpoch run.withdrawable).toNat = _
    rw [record, UInt64.toNat_max, (addChecked_ok_iff.mp run.withdrawableOk).2, Nat.max_comm]
  · rw [found] at readOk
    cases readOk
    exact absurd notStarted exiting

/-- After a slashing at epoch `s`, the slashed record has a due epoch `a ≥ s + floor(V / 2)`.

That holds whether or not the validator had started to exit, since then `w ≥ s + V`.

The charge is assessed at `a` only if processing reaches it. -/
theorem slashValidator_exists_due {state after : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator)
    (computed : slashValidator config state index whistleblower = .ok after) :
    ∃ slashed a, getValidator after index = .ok slashed ∧ SlashingPenaltyDue preset a slashed ∧
      (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ≤ a.toNat := by
  -- Either way the withdrawable epoch is at least `s + V`.
  obtain ⟨slashed, read, flag, late⟩ : ∃ slashed, getValidator after index = .ok slashed ∧
      slashed.slashed = true ∧
      (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
        slashed.withdrawableEpoch.toNat := by
    by_cases fresh : validator.exitEpoch = FAR_FUTURE_EPOCH
    · obtain ⟨slashed, read, flag, -, value⟩ :=
        slashValidator_withdrawableEpoch_of_fresh found fresh computed
      exact ⟨slashed, read, flag, by rw [value]; exact Nat.le_max_left _ _⟩
    · obtain ⟨slashed, read, flag, -, value⟩ :=
        slashValidator_withdrawableEpoch_of_exiting found fresh computed
      exact ⟨slashed, read, flag, by rw [value]; exact Nat.le_max_left _ _⟩
  have half : (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat =
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 := UInt64.toNat_div _ _
  obtain ⟨due, value⟩ := slashingPenaltyDue_at (preset := preset) flag (by omega)
  exact ⟨slashed, _, read, due, by omega⟩

/-! ## The slashed balances that a slashing writes -/

/-- The slashed balance at position `j` of the vector, as a natural number, and 0 outside it. -/
def slashingsEntry (state : BeaconState preset fork) (j : Nat) : Nat :=
  (state.slashings.elements[j]?.map UInt64.toNat).getD 0

/-- A slashing adds the effective balance of its validator at position `s mod V`, and only there.

Here `s` is the epoch of the slashing. -/
theorem slashValidator_slashingsEntry {state after : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator)
    (computed : slashValidator config state index whistleblower = .ok after) (j : Nat) :
    slashingsEntry after j = slashingsEntry state j +
      if j = (getCurrentEpoch state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat then
        validator.effectiveBalance.toNat
      else 0 := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  -- The writes after the vector is written keep it.
  have written : run.result.slashings = run.slashings := by
    have last : run.whistleblowerPaid.slashings = run.raised.slashings := by
      have frame := increaseBalance_frame run.whistleblowerPaidOk
      rw [frame]
    have raised : run.raised.slashings = run.lowered.slashings := by
      have frame := increaseBalance_frame run.raisedOk
      rw [frame]
    have lowered : run.lowered.slashings = run.slashings := by
      obtain ⟨_, loweredEq⟩ := decreaseBalance_eq_ok_iff.mp run.loweredOk
      rw [loweredEq]
      rfl
    rw [run.result_writes]
    exact last.trans (raised.trans lowered)
  have marked : run.marked.slashings = state.slashings := by
    have exited := slashings_initiateValidatorExit run.exitedOk
    obtain ⟨_, markedEq⟩ := setValidator_ok run.markedOk
    rw [markedEq]
    exact exited
  -- The exit keeps the effective balance of the record.
  obtain ⟨-, -, -, exited, exitedOk, balance⟩ :=
    effectiveBalance_initiateValidatorExit found run.exitedOk
  rw [run.validatorOk, Except.ok.injEq] at exitedOk
  subst exitedOk
  -- The vector is written at position `s mod V`.
  have plain : writeCircular run.marked.slashings.elements (getCurrentEpoch state) run.total =
      .ok run.slashings.elements := by
    rw [← writeCircularRooted_elements, run.slashingsOk]
    rfl
  have read := run.slashedOk
  obtain ⟨_, total⟩ := addChecked_ok_iff.mp run.totalOk
  unfold writeCircular at plain
  unfold readCircular at read
  split at plain
  · cases plain
  rename_i nonzero
  simp only [nonzero, ↓reduceDIte, Except.ok.injEq] at read
  rw [Except.ok.injEq] at plain
  unfold slashingsEntry
  rw [written, ← plain, marked, Vector.getElem?_set]
  rw [marked] at read
  rw [← balance]
  have position : ((getCurrentEpoch state) % preset.EPOCHS_PER_SLASHINGS_VECTOR).toNat =
      (getCurrentEpoch state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat :=
    UInt64.toNat_mod _ _
  by_cases here : j = (getCurrentEpoch state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  · subst here
    have inside : (getCurrentEpoch state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat <
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat := position ▸ toNat_mod_lt nonzero
    simp only [position, ↓reduceIte, Option.map_some, Option.getD_some, total, ← read,
      Vector.getElem?_eq_getElem inside]
  · have other : ((getCurrentEpoch state) % preset.EPOCHS_PER_SLASHINGS_VECTOR).toNat ≠ j := by
      rw [position]
      exact fun same => here same.symm
    simp only [other, ↓reduceIte, here, Nat.add_zero]

/-! ## When the bucket of the slashing is still in the vector -/

/-- The charge comes before `s + V` exactly when `d + W + 1 ≤ V + floor(V / 2)`.

The charge is at `max(s + V, s + d + W) - floor(V / 2)`, for a vector of two epochs or more. -/
theorem assessment_lt_iff {V W s d : Nat} (two : 2 ≤ V) :
    max (s + V) (s + d + W) - V / 2 < s + V ↔ d + W + 1 ≤ V + V / 2 := by
  simp only [Nat.max_def]
  split <;> omega

/-- The reset of epoch `e` clears position `(e + 1) mod V`.

From the slashing epoch `s`, a reset before epoch `a` clears position `s mod V` iff `s + V ≤ a`.

The first such reset is that of epoch `s + V - 1`. -/
theorem exists_reset_iff {V s a : Nat} (positive : 0 < V) :
    (∃ e, s ≤ e ∧ e < a ∧ (e + 1) % V = s % V) ↔ s + V ≤ a := by
  constructor
  · rintro ⟨e, low, high, same⟩
    -- `e + 1 - s` is a positive multiple of `V`.
    have divides : V ∣ e + 1 - s := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same)
    have far := Nat.le_of_dvd (by omega) divides
    omega
  · intro late
    refine ⟨s + V - 1, by omega, by omega, ?_⟩
    rw [show s + V - 1 + 1 = s + V by omega, Nat.add_mod_right]

/-- The largest delay to the exit epoch at which the bucket of the slashing is still held.

It is `V + floor(V / 2) - 1 - W` on natural numbers, with `V = EPOCHS_PER_SLASHINGS_VECTOR`.

Here `W` is `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

When it would be negative it reads 0, and then no delay meets `d + W + 1 ≤ V + floor(V / 2)`. -/
def slashingRetentionBound (preset : Preset) (config : Config) : Nat :=
  preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 - 1 -
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- On mainnet the bound is 12,031 epochs. -/
theorem slashingRetentionBound_mainnet :
    slashingRetentionBound Preset.mainnet Config.mainnet = 12031 := by decide

/-- On mainnet the bucket is held exactly when the delay to the exit epoch is at most 12,031. -/
theorem slashingRetained_iff_mainnet (d : Nat) :
    d + Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1 ≤
        Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat +
          Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ↔
      d ≤ slashingRetentionBound Preset.mainnet Config.mainnet := by
  rw [slashingRetentionBound_mainnet]
  have delay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  have vector : Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 8192 := by decide
  rw [delay, vector]
  omega

/-- On minimal `V + floor(V / 2) ≤ W`, so no delay `d ≥ 0` keeps the bucket of the slashing.

That covers a validator that had not started to exit, or one whose exit is at or after `s`.

A validator that had exited before its slashing is not covered.

`slashingRetained_minimal_late_evidence` gives one that is retained. -/
theorem slashingNeverRetained_minimal (d : Nat) :
    ¬ d + Config.minimal.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1 ≤
        Preset.minimal.EPOCHS_PER_SLASHINGS_VECTOR.toNat +
          Preset.minimal.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 := by
  have delay : Config.minimal.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  have vector : Preset.minimal.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 64 := by decide
  rw [delay, vector]
  omega

/-- Take a validator that had started to exit, with `w₀` its withdrawable epoch before.

Then the charge comes before `s + V` exactly when `max(w₀, s + V) < s + V + floor(V / 2)`. -/
theorem assessment_lt_iff_of_exiting {V s old : Nat} :
    max old (s + V) - V / 2 < s + V ↔ max old (s + V) < s + V + V / 2 := by
  simp only [Nat.max_def]
  split <;> omega

/-- On minimal the bucket can be retained for a validator that exited before its slashing.

It exits at `x`, so `w₀ = x + W`, and evidence of an earlier double vote slashes it later.

That is at `s = x + 200`.

It is still slashable, since `s < w₀`; then `w = s + V` and the charge at `s + 32` keeps the bucket.
-/
theorem slashingRetained_minimal_late_evidence (x : Nat) :
    max (x + Config.minimal.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
        (x + 200 + Preset.minimal.EPOCHS_PER_SLASHINGS_VECTOR.toNat) <
      x + 200 + Preset.minimal.EPOCHS_PER_SLASHINGS_VECTOR.toNat +
        Preset.minimal.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ∧
    x + 200 < x + Config.minimal.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  have delay : Config.minimal.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  have vector : Preset.minimal.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 64 := by decide
  rw [delay, vector]
  omega

/-! ## The charge -/

/-- The stake of an attesting set: the effective balances of its core and its orbit. -/
def attestingStake (state : BeaconState preset fork) (attestingSet : AttestingSet preset) : Nat :=
  stake (fun index => balanceAt state index.toNat) attestingSet.members.toFinset

/-- The charge per increment of effective balance: `floor(min(S M, T) / floor(T / I))`.

`S` is the sum of the vector, `M` the multiplier, `T` the active balance and `I` the increment. -/
def slashingPerIncrement (increment total sum multiplier : Nat) : Nat :=
  min (sum * multiplier) total / (total / increment)

/-- From PQ, the active balance is the stake of the current attesting set, at least one increment.

Each member must be a position of the registry, and the stake must fit 64 bits. -/
theorem getTotalActiveBalance_ok_iff_of_pq (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {total : Gwei} :
    getTotalActiveBalance state = .ok total ↔ ∃ attestingSet,
      getAttestingSet state pq (getCurrentEpoch state) = .ok attestingSet ∧
      (∀ index ∈ attestingSet.members, index.toNat < state.validators.data.size) ∧
      attestingStake state attestingSet < 2 ^ 64 ∧
      total.toNat =
        max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (attestingStake state attestingSet) := by
  simp only [getTotalActiveBalance, getActiveValidatorIndicesChecked, pq, ↓reduceDIte,
    bind_ok_iff, pure, Except.pure]
  constructor
  · rintro ⟨indices, ⟨attestingSet, held, members⟩, weighed⟩
    cases members
    exact ⟨attestingSet, held, getTotalBalance_ok_iff_stake.mp weighed⟩
  · rintro ⟨attestingSet, held, weighed⟩
    exact ⟨_, ⟨attestingSet, held, rfl⟩, getTotalBalance_ok_iff_stake.mpr weighed⟩

/-- From PQ the multiplier of the slashings is that of Bellatrix. -/
theorem parameters_multiplier_of_pq (pq : .pq ≤ fork) :
    (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER =
      preset.PROPORTIONAL_SLASHING_MULTIPLIER_BELLATRIX := by
  have bellatrix : fork ≥ .bellatrix := Nat.le_trans (by decide) pq
  simp [parameters, bellatrix]

/-- The multiplier is 3 on mainnet and on minimal. -/
theorem multiplier_mainnet_minimal :
    Preset.mainnet.PROPORTIONAL_SLASHING_MULTIPLIER_BELLATRIX = 3 ∧
      Preset.minimal.PROPORTIONAL_SLASHING_MULTIPLIER_BELLATRIX = 3 := by decide

/-- From PQ, the slashings lower each balance by its charge when it is due.

The charge is the charge per increment times the effective balance in increments.

`T` is the stake of the current attesting set, at least one increment. -/
theorem processSlashings_charge_of_pq (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (indexable : state.RegistryIndexable) (computed : processSlashings state = .ok after) :
    ∃ attestingSet sum,
      getAttestingSet state pq (getCurrentEpoch state) = .ok attestingSet ∧
      slashingsSum state = .ok sum ∧
      sum.toNat * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64 ∧
      ∀ i, (i < state.validators.data.size → ∃ validator,
        state.validators.data[i]? = some validator ∧
        after.balances.data[i]?.map UInt64.toNat = state.balances.data[i]?.map fun balance =>
          balance.toNat - if SlashingPenaltyDue preset (getCurrentEpoch state) validator then
            slashingPerIncrement preset.EFFECTIVE_BALANCE_INCREMENT.toNat
                (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (attestingStake state attestingSet))
                sum.toNat (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat *
              (validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
          else 0) ∧
      (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  obtain ⟨total, sum, totalOk, sumOk, fits, balances⟩ :=
    processSlashings_balances_toNat_of_electra (Nat.le_trans (by decide) pq) indexable computed
  obtain ⟨attestingSet, held, -, -, value⟩ := (getTotalActiveBalance_ok_iff_of_pq pq).mp totalOk
  refine ⟨attestingSet, sum, held, sumOk, fits, ?_⟩
  rw [← value]
  exact balances

/-- With whole increments, the charge reaches the effective balance exactly when `T ≤ S M`.

The active balance `T` and the effective balance `b` must be whole positive numbers of increments.

Without that, `floor(T / I) I ≤ S M < T` would charge the whole balance with `S M < T`. -/
theorem slashingCharge_whole_iff {increment total sum multiplier balance : Nat}
    (positive : 0 < increment) (alignedTotal : increment ∣ total) (atLeast : increment ≤ total)
    (alignedBalance : increment ∣ balance) (nonzero : 0 < balance) :
    balance ≤ slashingPerIncrement increment total sum multiplier * (balance / increment) ↔
      total ≤ sum * multiplier := by
  obtain ⟨count, rfl⟩ := alignedTotal
  obtain ⟨units, rfl⟩ := alignedBalance
  have countPositive : 0 < count := by
    rcases Nat.eq_zero_or_pos count with zero | pos
    · subst zero
      omega
    · exact pos
  have unitsPositive : 0 < units := by
    rcases Nat.eq_zero_or_pos units with zero | pos
    · subst zero
      omega
    · exact pos
  unfold slashingPerIncrement
  rw [Nat.mul_div_cancel_left _ positive, Nat.mul_div_cancel_left _ positive,
    Nat.mul_comm increment units]
  -- Both sides count `units` increments, so the test is on the charge per increment.
  have perIncrement :
      units * increment ≤ min (sum * multiplier) (increment * count) / count * units ↔
        increment ≤ min (sum * multiplier) (increment * count) / count := by
    rw [Nat.mul_comm units increment]
    exact ⟨fun le => Nat.le_of_mul_le_mul_right le unitsPositive,
      fun le => Nat.mul_le_mul_right _ le⟩
  rw [perIncrement, Nat.le_div_iff_mul_le countPositive, Nat.mul_comm increment count]
  constructor
  · intro le
    exact (le_min_iff.mp le).1
  · intro le
    exact le_min le (Nat.le_refl _)

/-- With aligned effective balances the active balance of PQ is a whole number of increments. -/
theorem dvd_attestingTotal_of_aligned {state : BeaconState preset fork}
    (aligned : EffectiveBalancesAligned state) (attestingSet : AttestingSet preset) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣
      max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (attestingStake state attestingSet) := by
  rcases Nat.le_total preset.EFFECTIVE_BALANCE_INCREMENT.toNat (attestingStake state attestingSet)
    with le | le
  · rw [Nat.max_eq_right le]
    unfold attestingStake stake
    exact Finset.dvd_sum fun index _ => dvd_balanceAt_of_aligned aligned (dvd_refl _) _
  · rw [Nat.max_eq_left le]

/-- From PQ, with aligned effective balances, a due charge takes the whole balance iff `T ≤ 3 S`.

The multiplier of the fork stands in place of 3. -/
theorem processSlashings_whole_iff_of_pq (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (indexable : state.RegistryIndexable) (aligned : EffectiveBalancesAligned state)
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (computed : processSlashings state = .ok after) :
    ∃ attestingSet sum,
      getAttestingSet state pq (getCurrentEpoch state) = .ok attestingSet ∧
      slashingsSum state = .ok sum ∧
      ∀ validator ∈ state.validators.data, 0 < validator.effectiveBalance.toNat →
        (validator.effectiveBalance.toNat ≤
            slashingPerIncrement preset.EFFECTIVE_BALANCE_INCREMENT.toNat
                (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (attestingStake state attestingSet))
                sum.toNat (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat *
              (validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ↔
          max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (attestingStake state attestingSet) ≤
            sum.toNat * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat) := by
  obtain ⟨attestingSet, sum, held, sumOk, -, -⟩ :=
    processSlashings_charge_of_pq pq indexable computed
  refine ⟨attestingSet, sum, held, sumOk, fun validator member nonzero => ?_⟩
  have alignedBalance : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣
      validator.effectiveBalance.toNat := by
    have zero := aligned validator member
    exact Nat.dvd_of_mod_eq_zero (by simpa [UInt64.toNat_mod] using congrArg UInt64.toNat zero)
  exact slashingCharge_whole_iff positive (dvd_attestingTotal_of_aligned aligned attestingSet)
    (Nat.le_max_left _ _) alignedBalance nonzero

end EthLib.Consensus
