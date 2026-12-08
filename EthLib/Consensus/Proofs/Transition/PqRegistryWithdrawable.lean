module

public import EthLib.Consensus.Proofs.Transition.PqSeatWrites
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Block
import Mathlib.Tactic.Set

/-!
# Proofs: the withdrawable epochs that the PQ registry updates write

From PQ the registry updates prune the records, run the pass, update the seats and exit the
unseated entrants. An unseated entrant exits at once and was never activated.
-/

@[expose] public section

namespace EthLib.Consensus.PqRegistryWithdrawable

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {state : BeaconState preset fork}

/-- The exit queue gives an epoch past the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
private theorem exitQueue_lt {exitBalance : Gwei} {queued : BeaconState preset fork}
    {exitEpoch : Epoch}
    (computed : exitQueue config state exitBalance = .ok (queued, exitEpoch)) :
    (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < exitEpoch.toNat := by
  unfold exitQueue at computed
  split at computed
  · rename_i electra
    have early := (computeExitEpochAndUpdateChurn_first computed).1
    omega
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨epoch, epochOk, -, rfl⟩ := computed
    simp only [exitQueueEpoch, bind_ok_iff, liftArith, mapError_ok_iff] at epochOk
    obtain ⟨earliest, earliestOk, _, _, rest⟩ := epochOk
    have earliestEq := (computeActivationExitEpoch_ok_iff.mp earliestOk).2
    have latest := UInt64.le_iff_toNat_le.mp (le_foldl_maxExitEpoch
      (state.validators.data.toList.filter (·.exitEpoch != FAR_FUTURE_EPOCH)) earliest).1
    split at rest
    · have := (addChecked_ok_iff.mp (mapError_ok_iff.mp rest)).2
      simp only [UInt64.reduceToNat] at this
      omega
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      omega

private theorem exitQueue_lt_removed {exitBalance : Gwei} {queued : BeaconState preset fork}
    {exitEpoch : Epoch} {index : ValidatorIndex}
    (computed : exitQueue config (removeValidatorPqRegistration state index) exitBalance =
      .ok (queued, exitEpoch)) :
    (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < exitEpoch.toNat :=
  exitQueue_lt (state := removeValidatorPqRegistration state index) computed

/-- The validator keeps its activation epoch, and keeps its withdrawable epoch or gets one past
the bound. -/
def Inv (bound : Nat) (x y : Validator) : Prop :=
  y.activationEpoch = x.activationEpoch ∧
    (y.withdrawableEpoch = x.withdrawableEpoch ∨ bound < y.withdrawableEpoch.toNat)

theorem Inv.refl (bound : Nat) (x : Validator) : Inv bound x x := ⟨rfl, .inl rfl⟩

theorem Inv.trans {bound : Nat} {x y z : Validator} (one : Inv bound x y) (two : Inv bound y z) :
    Inv bound x z := by
  refine ⟨two.1.trans one.1, ?_⟩
  rcases two.2 with same | late
  · rcases one.2 with same' | late'
    · exact .inl (same.trans same')
    · exact .inr (same ▸ late')
  · exact .inr late

/-- Each validator is related, and the slot and the registry size stay. -/
def Rel (bound : Nat) (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ t.validators.data.size = s.validators.data.size ∧
    ∀ (i : Nat) (x : Validator), s.validators.data[i]? = some x →
      ∃ y, t.validators.data[i]? = some y ∧ Inv bound x y

theorem Rel.refl (bound : Nat) (s : BeaconState preset fork) : Rel bound s s :=
  ⟨rfl, rfl, fun _ x read => ⟨x, read, .refl _ _⟩⟩

theorem Rel.trans {bound : Nat} {s m t : BeaconState preset fork} (one : Rel bound s m)
    (two : Rel bound m t) : Rel bound s t := by
  refine ⟨two.1.trans one.1, two.2.1.trans one.2.1, fun i x read => ?_⟩
  obtain ⟨y, mid, xy⟩ := one.2.2 i x read
  obtain ⟨z, last, yz⟩ := two.2.2 i y mid
  exact ⟨z, last, xy.trans yz⟩

/-- A write at one position that relates the old validator to the new one. -/
theorem Rel.setValidatorAt {bound : Nat} {s t : BeaconState preset fork} {position : Nat}
    {old new : Validator} (found : getValidatorAt s position = .ok old)
    (set : s.setValidatorAt position new = .ok t) (inv : Inv bound old new) : Rel bound s t := by
  have read := getValidatorAt_eq_ok_iff.mp found
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, by simp [BeaconState.putValidator], fun i x at_ => ?_⟩
  by_cases same : i = position
  · subst same
    rw [read] at at_
    cases at_
    exact ⟨new, by simp [BeaconState.putValidator,
      EthLib.Serialization.Ssz.RootedForkList.data_set, inside], inv⟩
  · refine ⟨x, ?_, .refl _ _⟩
    simp only [BeaconState.putValidator, EthLib.Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact at_

/-- From PQ an exit keeps every activation epoch, and gives a late withdrawable epoch. -/
theorem Rel.exit {s t : BeaconState preset fork} {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) :
    Rel ((getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) s t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawable, queue, summed, written⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _ _
  have late := exitQueue_lt_removed queue
  have sum := (addChecked_ok_iff.mp summed).2
  obtain ⟨left, earliest, rfl⟩ := exitQueue_eq queue
  rw [setValidator_eq_setValidatorAt] at written
  have read : getValidatorAt (removeValidatorPqRegistration s index) index.toNat = .ok v := by
    rw [← getValidator_eq_getValidatorAt]; exact found
  have step := Rel.setValidatorAt (old := v) (bound := (getCurrentEpoch s).toNat +
      preset.MAX_SEED_LOOKAHEAD.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (s := { removeValidatorPqRegistration s index with
      exitBalanceToConsume := left, earliestExitEpoch := earliest })
    read written
    ⟨rfl, .inr (by simp only; omega)⟩
  exact step

/-- From PQ the pass over the validators relates each step, at the epoch of its state. -/
theorem Rel.registryEntry (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    {index : Nat} (computed : updateRegistryEntryElectra config 0 s index = .ok t) :
    Rel ((getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) s t := by
  unfold updateRegistryEntryElectra at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨v, found, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    exact .setValidatorAt found set ⟨rfl, .inl rfl⟩
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact .exit exited
  split at computed
  · rename_i eligible
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eligible
    exact absurd eligible.1 (Nat.not_lt_of_le pq)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact .refl _ _

theorem epoch_eq {s t : BeaconState preset fork} (slot : t.slot = s.slot) :
    getCurrentEpoch t = getCurrentEpoch s := by
  simp only [getCurrentEpoch, slot]

/-- From PQ, the registry updates keep the withdrawable epoch of a validator.

Or they give it one past the lookahead and the delay.

Or they exit it as an unseated entrant that was never activated. -/
theorem withdrawableEpoch_of_unassigned_late_pq (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (ok : processRegistryUpdates config state = .ok after)
    (i : Nat) (v : Validator) (found : state.validators.data[i]? = some v) :
    ∃ w : Validator, after.validators.data[i]? = some w ∧
      (w.withdrawableEpoch = v.withdrawableEpoch ∨
        (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < w.withdrawableEpoch.toNat ∨
        (.pq ≤ fork ∧ v.activationEpoch = FAR_FUTURE_EPOCH ∧
          w.activationEpoch = FAR_FUTURE_EPOCH)) := by
  simp only [processRegistryUpdates, pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨pruned, prunedOk, updated, pass, seated, seatedOk, exited⟩ := ok
  set bound := (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  -- Pruning writes only the records.
  have pruneRel : Rel bound state pruned := by
    unfold pruneAttesterRecords at prunedOk
    obtain ⟨_, _, done⟩ := bind_ok_iff.mp prunedOk
    cases done
    exact .refl _ _
  -- The pass relates each step, at the epoch of the state.
  have passRel : Rel bound pruned updated := by
    refine foldlM_ok_invariant (Rel bound pruned) (fun a _ b held step => ?_) (.refl _ _) pass
    have one := Rel.registryEntry pq step
    rw [epoch_eq (held.1.trans pruneRel.1)] at one
    exact held.trans one
  obtain ⟨y, atUpdated, inv⟩ := (pruneRel.trans passRel).2.2 i v found
  -- The seat updates write only activation epochs, from FAR.
  obtain ⟨-, -, seats⟩ := processSeatUpdates_seatBooked seatedOk
  obtain ⟨z, atSeated, zy, act⟩ := seats i y atUpdated
  have zWithdrawable : z.withdrawableEpoch = y.withdrawableEpoch := by
    rw [← zy]
  -- The exits of the unseated entrants write only validators with no activation epoch.
  obtain ⟨-, exits⟩ := exitUnseatedEntrants_unactivated exited
  obtain ⟨w, atAfter, wz, same | ⟨far, -⟩⟩ := exits i z atSeated
  · subst same
    refine ⟨w, atAfter, ?_⟩
    rcases inv.2 with kept | late
    · exact .inl (zWithdrawable.trans kept)
    · exact .inr (.inl (zWithdrawable ▸ late))
  · refine ⟨w, atAfter, .inr (.inr ⟨pq, ?_, wz.trans far⟩)⟩
    rcases act with same | ⟨yFar, -⟩
    · rw [← inv.1, ← same, far]
    · rw [← inv.1, yFar]

theorem Inv.mono {small large : Nat} (le : small ≤ large) {x y : Validator}
    (inv : Inv large x y) : Inv small x y :=
  ⟨inv.1, inv.2.imp_right fun late => Nat.lt_of_le_of_lt le late⟩

theorem Rel.mono {small large : Nat} (le : small ≤ large) {s t : BeaconState preset fork}
    (rel : Rel large s t) : Rel small s t :=
  ⟨rel.1, rel.2.1, fun i x read =>
    let ⟨y, at_, inv⟩ := rel.2.2 i x read
    ⟨y, at_, inv.mono le⟩⟩

/-- With a positive delay, the exits of the unseated entrants keep each activation epoch, and
keep each withdrawable epoch or set it past the current epoch. -/
theorem Rel.exitUnseatedEntrants (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
    {s t : BeaconState preset fork} (computed : exitUnseatedEntrants config s = .ok t) :
    Rel (getCurrentEpoch s).toNat s t := by
  unfold EthLib.Consensus.exitUnseatedEntrants at computed
  refine foldlM_ok_invariant (Rel (getCurrentEpoch s).toNat s)
    (fun a position b held step => held.trans ?_) (.refl _ _) computed
  obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
  split at step
  · obtain ⟨withdrawable, sum, set⟩ := bind_ok_iff.mp step
    have value := (addChecked_ok_iff.mp (by simpa [liftArith, mapError_ok_iff] using sum)).2
    have positive := UInt64.lt_iff_toNat_lt.mp delay
    simp only [UInt64.toNat_zero] at positive
    refine .setValidatorAt found set ⟨rfl, .inr ?_⟩
    have same := congrArg UInt64.toNat (epoch_eq (s := s) (t := a) held.1)
    show (getCurrentEpoch s).toNat < withdrawable.toNat
    omega
  · cases step
    exact .refl _ _

/-- From PQ, with a positive delay, the registry updates keep the withdrawable epoch of a
validator, or set it past the current epoch. -/
theorem withdrawableEpoch_of_unassigned_pq (pq : .pq ≤ fork)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
    {state after : BeaconState preset fork}
    (ok : processRegistryUpdates config state = .ok after)
    (i : Nat) (v : Validator) (found : state.validators.data[i]? = some v) :
    ∃ w : Validator, after.validators.data[i]? = some w ∧
      (w.withdrawableEpoch = v.withdrawableEpoch ∨
        getCurrentEpoch state < w.withdrawableEpoch) := by
  simp only [processRegistryUpdates, pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨pruned, prunedOk, updated, pass, seated, seatedOk, exited⟩ := ok
  set bound := (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  have pruneRel : Rel bound state pruned := by
    unfold pruneAttesterRecords at prunedOk
    obtain ⟨_, _, done⟩ := bind_ok_iff.mp prunedOk
    cases done
    exact .refl _ _
  have passRel : Rel bound pruned updated := by
    refine foldlM_ok_invariant (Rel bound pruned) (fun a _ b held step => ?_) (.refl _ _) pass
    have one := Rel.registryEntry pq step
    rw [epoch_eq (held.1.trans pruneRel.1)] at one
    exact held.trans one
  obtain ⟨y, atUpdated, inv⟩ := (pruneRel.trans passRel).2.2 i v found
  -- The seat updates keep every withdrawable epoch and the slot.
  obtain ⟨seatSlot, -, seats⟩ := processSeatUpdates_seatBooked seatedOk
  obtain ⟨z, atSeated, zy, -⟩ := seats i y atUpdated
  have zWithdrawable : z.withdrawableEpoch = y.withdrawableEpoch := by rw [← zy]
  -- The exits keep it, or set it past the current epoch.
  have exitRel := Rel.exitUnseatedEntrants delay exited
  have slot : seated.slot = state.slot :=
    seatSlot.trans ((pruneRel.trans passRel).1)
  rw [epoch_eq slot] at exitRel
  obtain ⟨w, atAfter, -, kept | late⟩ := exitRel.2.2 i z atSeated
  · refine ⟨w, atAfter, ?_⟩
    rcases inv.2 with same | far
    · exact .inl (kept.trans (zWithdrawable.trans same))
    · exact .inr (UInt64.lt_iff_toNat_lt.mpr (by rw [kept, zWithdrawable]; omega))
  · exact ⟨w, atAfter, .inr (UInt64.lt_iff_toNat_lt.mpr late)⟩

end EthLib.Consensus.PqRegistryWithdrawable
