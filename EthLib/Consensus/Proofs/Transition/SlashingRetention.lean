module

public import EthLib.Consensus.Proofs.Transition.SlashingAssessment
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import Batteries.Data.UInt
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.SlashingsHistory
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
import EthLib.Consensus.Proofs.Transition.Totality.SlashedBlock
import EthLib.Serialization.Proofs.Ssz.Typed.Rooted

/-!
# Proofs: the bucket of a slashing along a run

Only two kinds of step write the vector of slashed balances.

A block raises entries: each slashing adds an effective balance at the position of its epoch.

The slot that ends epoch `e` clears the entry at position `(e + 1) mod V`.

Here `V` is `EPOCHS_PER_SLASHINGS_VECTOR`.

No other step, stage or upgrade writes the vector.

So the bucket of a slashing at epoch `s` stays, and only grows, up to the end of epoch `s + V - 1`.

That slot empties it, and later slashings at epochs `s + V`, `s + 2 V`, … refill it.

At a charge with `d + W + 1 ≤ V + floor(V / 2)` the bucket of `s` is still held.

Otherwise the run has passed the slot that emptied it, and the vector holds no slashing of `s`.

Source: pq-orbit c9ff9d9a8.

There `process_slashings_reset` is in phase0/beacon-chain.md and `slash_validator` in gloas.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Base.Fork}

/-! ## Writes of the vector -/

/-- Two states with the same vector read the same entries. -/
theorem slashingsEntry_eq_of_slashings {f g : Base.Fork} {a : BeaconState preset f}
    {b : BeaconState preset g} (same : b.slashings = a.slashings) (j : Nat) :
    slashingsEntry b j = slashingsEntry a j := by
  simp only [slashingsEntry, same]

/-- A write of the vector at epoch `i` replaces the entry at position `i mod V`, and only it. -/
theorem slashingsEntry_write {state : BeaconState preset fork} {i : UInt64} {value : Gwei}
    {slashings : Serialization.Ssz.RootedVector Gwei preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat}
    (written : writeCircularRooted state.slashings i value = .ok slashings) (j : Nat) :
    slashingsEntry { state with slashings } j =
      if j = i.toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat then value.toNat
      else slashingsEntry state j := by
  unfold writeCircularRooted at written
  split at written
  · cases written
  rename_i nonzero
  rw [Except.ok.injEq] at written
  subst written
  unfold slashingsEntry
  simp only [Serialization.Ssz.RootedVector.elements_set, Vector.getElem?_set]
  have position : (i % preset.EPOCHS_PER_SLASHINGS_VECTOR).toNat =
      i.toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat :=
    UInt64.toNat_mod _ _
  by_cases here : j = i.toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  · subst here
    simp only [position, ↓reduceIte, Option.map_some, Option.getD_some]
  · have other : (i % preset.EPOCHS_PER_SLASHINGS_VECTOR).toNat ≠ j := by
      rw [position]
      exact fun same => here same.symm
    simp only [other, ↓reduceIte, here]

/-! ## The epoch transition -/

/-- An epoch stage other than the reset keeps the vector. -/
theorem EpochStage.Edge.slashings_eq {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t) (other : stage ≠ .slashingsReset) :
    t.slashings = s.slashings := by
  by_cases history : stage = .history
  · subst history
    simp only [EpochStage.Edge] at edge
    split at edge
    · obtain ⟨-, -, rest⟩ := processHistoricalSummariesUpdate_eq edge
      split at rest
      · obtain ⟨_, _, _, _, _, restored⟩ := rest
        have same := congrArg BeaconState.slashings restored
        exact same
      · rw [rest]
    · obtain ⟨-, -, rest⟩ := processHistoricalRootsUpdate_eq _ edge
      split at rest
      · obtain ⟨_, _, _, restored⟩ := rest
        have same := congrArg BeaconState.slashings restored
        exact same
      · rw [rest]
  · exact (edge.slashingsHistory ⟨other, history⟩).1

/-- Stages without the reset keep the vector. -/
theorem EpochTrace.slashings_eq {stages : List EpochStage} {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages s t)
    (other : .slashingsReset ∉ stages) : t.slashings = s.slashings := by
  induction trace with
  | nil => rfl
  | cons step rest ih =>
    have edge := EpochStage.action_cases.mp step
    exact (ih fun member => other (List.mem_cons_of_mem _ member)).trans
      (edge.slashings_eq fun same => other (by simp [same]))

/-- Stages keep the slot. -/
private theorem trace_slot {stages : List EpochStage} {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) : t.slot = s.slot := by
  induction trace with
  | nil => rfl
  | cons step rest ih => exact ih.trans (EpochStage.action_cases.mp step).slot_eq

/-- The epoch transition of epoch `e` clears position `(e + 1) mod V` of the vector, and only it.
-/
theorem processEpoch_slashingsEntry {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) (j : Nat) :
    slashingsEntry after j =
      if j = ((getCurrentEpoch state).toNat + 1) % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat then 0
      else slashingsEntry state j := by
  obtain ⟨before, next, prior, reset, later⟩ := processEpoch_cut .slashingsReset computed
  have beforeSlashings := EpochTrace.slashings_eq prior (by decide)
  have afterSlashings := EpochTrace.slashings_eq later (by decide)
  have epoch : getCurrentEpoch before = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [trace_slot prior]
  have edge := EpochStage.action_cases.mp reset
  simp only [EpochStage.Edge] at edge
  obtain ⟨nextEpoch, slashings, nextValue, written, rfl⟩ := processSlashingsReset_eq edge
  rw [slashingsEntry_eq_of_slashings afterSlashings, slashingsEntry_write written,
    slashingsEntry_eq_of_slashings beforeSlashings, nextValue, epoch]
  rfl

/-- One slot step keeps the vector, unless it ends epoch `e`.

Then it clears position `(e + 1) mod V`, and only it. -/
theorem advanceSlotAcross_slashingsEntry {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (j : Nat) :
    slashingsEntry y.state j =
      if getCurrentEpoch y.state ≠ getCurrentEpoch x.state ∧
          j = ((getCurrentEpoch x.state).toNat + 1) % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
      then 0 else slashingsEntry x.state j := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  -- The upgrades keep the vector and the slot.
  have upgradedSlashings : y.state.slashings = advanced.slashings :=
    processUpgrades_induction (property := fun u => u.state.slashings = advanced.slashings)
      (fun prior stepOk => (upgradeNext_slashings stepOk).trans prior) rfl upgraded
  have epochY : getCurrentEpoch y.state = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [processUpgrades_slot upgraded]
  rw [slashingsEntry_eq_of_slashings upgradedSlashings, epochY]
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  -- The cache of the slot keeps the vector and the slot.
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedSlashings : run.cached.slashings = x.state.slashings := by
    rw [cachedEq]
  have cachedSlot : run.cached.slot = x.state.slot := by
    rw [cachedEq]
  have epochCached : getCurrentEpoch run.cached = getCurrentEpoch x.state := by
    unfold getCurrentEpoch
    rw [cachedSlot]
  have nextValue := run.next_toNat
  have epochNext : (getCurrentEpoch (AdvanceSlotRun.result run)).toNat =
      run.next.toNat / preset.SLOTS_PER_EPOCH.toNat := getCurrentEpoch_toNat _
  have epochX := getCurrentEpoch_toNat x.state
  have epochedOk := run.epochedOk
  by_cases boundary : run.next % preset.SLOTS_PER_EPOCH = 0
  · -- The slot ends the epoch: the transition runs, and the epoch moves on.
    rw [processEpochIfLastSlot_of_boundary boundary] at epochedOk
    have remainder : (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      have := congrArg UInt64.toNat boundary
      rwa [UInt64.toNat_mod, nextValue] at this
    have crossed : getCurrentEpoch (AdvanceSlotRun.result run) ≠ getCurrentEpoch x.state := by
      intro same
      have values := congrArg UInt64.toNat same
      rw [epochNext, epochX, nextValue] at values
      have split := Nat.mod_add_div (x.state.slot.toNat + 1) preset.SLOTS_PER_EPOCH.toNat
      have split' := Nat.mod_add_div x.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
      rw [values, remainder] at split
      generalize preset.SLOTS_PER_EPOCH.toNat * (x.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat)
        = whole at split split'
      omega
    show slashingsEntry run.epoched j = _
    rw [processEpoch_slashingsEntry epochedOk, slashingsEntry_eq_of_slashings cachedSlashings,
      epochCached]
    simp only [ne_eq, crossed, not_false_eq_true, true_and]
  · -- Inside the epoch nothing runs but the cache.
    rw [processEpochIfLastSlot_of_inside boundary, Except.ok.injEq] at epochedOk
    have same : getCurrentEpoch (AdvanceSlotRun.result run) = getCurrentEpoch x.state := by
      apply UInt64.toNat_inj.mp
      rw [epochNext, epochX, nextValue]
      apply Nat.succ_div_of_not_dvd
      intro divides
      apply boundary
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, nextValue, UInt64.toNat_zero]
      exact Nat.mod_eq_zero_of_dvd divides
    show slashingsEntry run.epoched j = _
    rw [← epochedOk, slashingsEntry_eq_of_slashings cachedSlashings]
    simp only [ne_eq, same, not_true_eq_false, false_and, ↓reduceIte]

/-! ## Blocks -/

/-- A block does not lower any entry of the vector. -/
theorem processBlock_slashingsEntry_le {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) (j : Nat) :
    slashingsEntry state j ≤ slashingsEntry after j := by
  obtain ⟨input, proposersDone, slashingsDone, head, proposersOk, slashingsOk, tail⟩ :=
    processBlock_slashings_folds computed
  let Grows := fun a b : BeaconState preset fork => ∀ j, slashingsEntry a j ≤ slashingsEntry b j
  have refl : ∀ a, Grows a a := fun _ _ => Nat.le_refl _
  have trans : ∀ {a b c}, Grows a b → Grows b c → Grows a c :=
    fun one two j => (one j).trans (two j)
  -- Each slashing adds to one entry.
  have slash : ∀ {a b : BeaconState preset fork} {index : ValidatorIndex}
      {validator : Validator}, getValidator a index = .ok validator →
      isSlashableValidator validator (getCurrentEpoch a) = true →
      slashValidator config a index = .ok b → Grows a b := fun found _ slashed j => by
    rw [slashValidator_slashingsEntry found slashed j]
    exact Nat.le_add_right _ _
  have proposers : Grows input proposersDone :=
    foldlM_ok_rel Grows refl trans (fun _ _ _ ok => by
      obtain ⟨run, -⟩ := processProposerSlashing_steps ok
      exact slash run.proposerOk run.slashable (slashValidator_of_processProposerSlashing ok))
      proposersOk
  have attesters : Grows proposersDone slashingsDone :=
    foldlM_ok_rel Grows refl trans (fun _ _ _ ok =>
      foldlM_slashIfSlashable_rel Grows refl trans slash
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) slashingsOk
  rw [slashingsEntry_eq_of_slashings tail, ← slashingsEntry_eq_of_slashings head]
  exact (proposers j).trans (attesters j)

/-! ## Runs -/

/-- A step does not lower entry `j`, unless it ends epoch `e` with `j = (e + 1) mod V`. -/
theorem Step.slashingsEntry_le {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (j : Nat)
    (kept : getCurrentEpoch y.state = getCurrentEpoch x.state ∨
      j ≠ ((getCurrentEpoch x.state).toNat + 1) % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) :
    slashingsEntry x.state j ≤ slashingsEntry y.state j := by
  cases step with
  | slot ok =>
    rw [advanceSlotAcross_slashingsEntry ok j]
    split
    · rename_i crossed
      rcases kept with same | other
      · exact absurd same crossed.1
      · exact absurd crossed.2 other
    · exact Nat.le_refl _
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact processBlock_slashingsEntry_le blockRun.processedOk j

/-- Along a run entry `j` does not fall, unless the run ends an epoch `e` with `j = (e + 1) mod V`.
-/
theorem Run.slashingsEntry_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (j : Nat) :
    (∀ e : Nat, (getCurrentEpoch x.state).toNat ≤ e → e < (getCurrentEpoch y.state).toNat →
      (e + 1) % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≠ j) →
    slashingsEntry x.state j ≤ slashingsEntry y.state j := by
  induction run with
  | nil => exact fun _ => Nat.le_refl _
  | @snoc middle last pre step ih =>
    intro avoid
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have high := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    refine (ih fun e early late => avoid e early (by omega)).trans (step.slashingsEntry_le j ?_)
    by_cases same : getCurrentEpoch last.state = getCurrentEpoch middle.state
    · exact .inl same
    · refine .inr fun cleared => avoid _ low ?_ cleared.symm
      have differ : (getCurrentEpoch last.state).toNat ≠ (getCurrentEpoch middle.state).toNat :=
        fun values => same (UInt64.toNat_inj.mp values)
      omega

/-- The cache of a slot and stages without the reset keep the vector and the epoch. -/
theorem slashingsEntry_of_cached {outer : ForkedBeaconState preset}
    {c t : BeaconState preset outer.fork} {stages : List EpochStage}
    (cached : processSlot outer.state = .ok c)
    (trace : EpochTrace (EpochStage.action config checks) stages c t)
    (noReset : .slashingsReset ∉ stages) :
    (∀ j, slashingsEntry t j = slashingsEntry outer.state j) ∧
      getCurrentEpoch t = getCurrentEpoch outer.state := by
  obtain ⟨writes, rfl⟩ := processSlot_ok cached
  refine ⟨fun j => (slashingsEntry_eq_of_slashings (EpochTrace.slashings_eq trace noReset) j), ?_⟩
  unfold getCurrentEpoch
  rw [trace_slot trace]

/-- Before epoch `s + V`, the bucket of epoch `s` has not fallen at a stage before the reset.

The run starts at a state of epoch `s`. -/
theorem Run.slashingsEntry_le_of_early {x outer : ForkedBeaconState preset}
    {c t : BeaconState preset outer.fork} {stages : List EpochStage}
    (run : Run config checks x outer) (cached : processSlot outer.state = .ok c)
    (trace : EpochTrace (EpochStage.action config checks) stages c t)
    (noReset : .slashingsReset ∉ stages)
    (early : (getCurrentEpoch t).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) :
    slashingsEntry x.state
        ((getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) ≤
      slashingsEntry t
        ((getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) := by
  obtain ⟨entries, epoch⟩ := slashingsEntry_of_cached cached trace noReset
  rw [entries]
  rw [epoch] at early
  apply run.slashingsEntry_le
  intro e low high same
  rcases Nat.eq_zero_or_pos preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat with zero | positive
  · rw [zero, Nat.mod_zero, Nat.mod_zero] at same
    omega
  · have late := (exists_reset_iff positive).mp ⟨e, low, high, same⟩
    omega

/-- From epoch `s + V` on, the run has passed the slot that ends epoch `s + V - 1`.

That slot empties the bucket of epoch `s`, the position `s mod V`. -/
theorem Run.slashingsEntry_cleared {x outer : ForkedBeaconState preset}
    (run : Run config checks x outer) (positive : 0 < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    (late : (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
      (getCurrentEpoch outer.state).toNat) :
    ∃ (z n : ForkedBeaconState preset) (pre : Run config checks x z)
      (ok : advanceSlotAcross config checks z = .ok n) (rest : Run config checks n outer),
      run = (pre.snoc (Step.slot ok)).append rest ∧
      (getCurrentEpoch z.state).toNat + 1 =
        (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ∧
      slashingsEntry n.state
        ((getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) = 0 := by
  obtain ⟨z, n, pre, ok, rest, split, hz, hn⟩ := run.cross_split
    ((getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat - 1)
    (by omega) (by omega)
  refine ⟨z, n, pre, ok, rest, split, by omega, ?_⟩
  rw [advanceSlotAcross_slashingsEntry ok]
  have crossed : getCurrentEpoch n.state ≠ getCurrentEpoch z.state := fun same => by
    rw [same] at hn
    omega
  have position : (getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat =
      ((getCurrentEpoch z.state).toNat + 1) % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat := by
    rw [hz, show (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat - 1 + 1
      = (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat by omega,
      Nat.add_mod_right]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨crossed, position⟩)

/-- The bucket of a slashing at the charge of its validator.

Let `s` be the epoch of the run's first state, where the validator is slashed with an exit.

Let its withdrawable epoch be `max(s + V, s + d + W)`, as a slashing at `s` sets it.

Take the slashings stage of a later epoch at which its penalty is due.

If `d + W + 1 ≤ V + floor(V / 2)`, the bucket of `s` has not fallen since the start.

Otherwise the run has passed the slot that ends epoch `s + V - 1` and empties that bucket. -/
theorem Run.slashingBucket_at_charge {x outer : ForkedBeaconState preset}
    {c t : BeaconState preset outer.fork}
    (run : Run config checks x outer) (caps : CapOrder preset)
    (cached : processSlot outer.state = .ok c)
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry] c t)
    (two : 2 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    (i : Nat) (v w : Validator)
    (before : x.state.validators.data[i]? = some v) (after : t.validators.data[i]? = some w)
    (slashed : v.slashed = true) (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) {d : Nat}
    (withdrawable : v.withdrawableEpoch.toNat =
      max ((getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
        ((getCurrentEpoch x.state).toNat + d + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    (due : SlashingPenaltyDue preset (getCurrentEpoch t) w)
    (fits : (getCurrentEpoch t).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 < 2 ^ 64) :
    (d + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1 ≤
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 →
      slashingsEntry x.state
          ((getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) ≤
        slashingsEntry t
          ((getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)) ∧
    (preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 <
        d + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1 →
      ∃ (z n : ForkedBeaconState preset) (pre : Run config checks x z)
        (ok : advanceSlotAcross config checks z = .ok n) (rest : Run config checks n outer),
        run = (pre.snoc (Step.slot ok)).append rest ∧
        (getCurrentEpoch z.state).toNat + 1 =
          (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ∧
        slashingsEntry n.state
          ((getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) = 0) := by
  -- The penalty is due at `a` with `a + floor(V / 2) = w`, and `w` is that of the start.
  have charged := ((run.slashingPenaltyDue_iff_of_slashed caps cached trace i v w before after
    slashed assigned).2.mp due)
  have chargedNat := congrArg UInt64.toNat charged
  rw [UInt64.toNat_add, UInt64.toNat_div, Nat.mod_eq_of_lt (by simpa using fits),
    withdrawable] at chargedNat
  simp only [UInt64.reduceToNat] at chargedNat
  have epoch := (slashingsEntry_of_cached cached trace (by decide)).2
  refine ⟨fun retained => ?_, fun dropped => ?_⟩
  · apply run.slashingsEntry_le_of_early cached trace (by decide)
    have := (assessment_lt_iff (s := (getCurrentEpoch x.state).toNat) two).mpr retained
    rw [← chargedNat] at this
    omega
  · apply run.slashingsEntry_cleared (by omega)
    have := mt (assessment_lt_iff (s := (getCurrentEpoch x.state).toNat) (d := d)
      (W := config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) two).mp (by omega)
    rw [← chargedNat] at this
    rw [← epoch]
    omega

end EthLib.Consensus
