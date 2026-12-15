module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.ActiveKeptPq
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import Batteries.Data.UInt

/-!
# Proofs: a validator active after the upgrade to PQ keeps its exit

The upgrade to PQ keeps each assigned exit epoch, or lowers it to the upgrade epoch from after it.

A validator with a lowered exit is not active at the upgrade epoch.

So a validator active at the first PQ state keeps its exit epoch across the upgrade.

On a reachable state its exit is unassigned there, before and after the upgrade.

Heze removes a validator's registration when its exit or consolidation starts.

So a registered validator has no exit, and an unregistered one is lowered to the upgrade epoch.

A departure charge books a validator's exit at the epoch its step assigns.

Along any run the validator exits at that epoch, or the upgrade lowered it to `PQ_FORK_EPOCH`.

A charge of a validator active at a PQ state of the run is exact.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## At the upgrade -/

/-- A validator active at the epoch of the first PQ state has the exit epoch it had before.

The upgrade lowers an exit only to the upgrade epoch, where the validator is then inactive. -/
theorem upgradeToPq_exitEpoch_of_active {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (later : post.validators.data[i]? = some w)
    (active : isActiveValidator w (getCurrentEpoch post) = true) :
    w.exitEpoch = v.exitEpoch := by
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, (upgradeToPq_builderFields ok rfl).1]
  rcases (upgradeToPq_epochs ok before later).2 with same | ⟨fell, -⟩
  · exact same
  · simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, epoch, fell] at active
    exact absurd active.2 (UInt64.lt_irrefl _)

/-- With each registration naming an unexited validator, an active validator has no exit.

Its exit is unassigned before and after the upgrade.

The case of an assigned exit that the upgrade keeps does not occur.

A registered validator has no exit, and the upgrade lowers an unregistered one's exit.

`Run.registeredEligible` and `advanceSlot_registeredEligible` give `eligible` on a reached state. -/
theorem upgradeToPq_exit_far_of_active {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (eligible : RegisteredValidatorsEligible.Eligible pre (by decide)) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (later : post.validators.data[i]? = some w)
    (active : isActiveValidator w (getCurrentEpoch post) = true) :
    v.exitEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  have same := upgradeToPq_exitEpoch_of_active ok before later active
  refine (Classical.byContradiction fun assigned => ?_ : v.exitEpoch = FAR_FUTURE_EPOCH) |>
    fun far => ⟨far, same.trans far⟩
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, (upgradeToPq_builderFields ok rfl).1]
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨size, -⟩ := computeValidators_spec (upgradeToPq_validators ok merge)
  obtain ⟨u, atMerged, -⟩ := (removeUnfinalizedPqRegistrations_positions merge).2.2 i v before
  obtain ⟨u', atMerged', exits⟩ := removeUnfinalizedPqRegistrations_exits merge i v before
  obtain rfl : u = u' := Option.some.inj (atMerged.symm.trans atMerged')
  have kept : u.exitEpoch = v.exitEpoch := (exits.resolve_right fun moved => assigned moved.1).1
  have inMerged := (Array.getElem?_eq_some_iff.mp atMerged).1
  have inPost : i < post.validators.data.size := by rw [size]; exact inMerged
  -- A registration of the filtered state was one before it, whose validator has no exit.
  have unregistered : (pqRegisteredIndices merged).contains i = false := by
    cases registered : (pqRegisteredIndices merged).contains i
    · rfl
    · obtain ⟨r, member, named⟩ := pqRegisteredIndices_named registered
      obtain ⟨x, read, far, -⟩ := eligible.removeUnfinalizedPqRegistrations r
        (by rw [← merge] at member; exact (Array.mem_filter.mp member).1)
      rw [named, merge, atMerged] at read
      cases read
      exact absurd (kept.symm.trans far) assigned
  have computed := computeValidators_step (upgradeToPq_validators ok merge) i inMerged inPost
  rw [unregistered, (Array.getElem?_eq_some_iff.mp atMerged).2,
    removeUnfinalizedPqRegistrations_epoch merge] at computed
  -- Unregistered, its exit is at most the upgrade epoch, so it is not active there.
  have lowered := upgradePqValidator_eq computed
  simp only [Bool.false_eq_true, ite_false] at lowered
  have exit : w.exitEpoch = min u.exitEpoch (getCurrentEpoch pre) := by
    rw [Array.getElem?_eq_getElem inPost] at later
    cases later
    simp only [lowered, upgradePqKeys_exitEpoch]
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, epoch, exit] at active
  exact absurd (UInt64.lt_of_lt_of_le active.2
    (by rw [UInt64.min_def]; split <;> [assumption; exact UInt64.le_refl _])) (UInt64.lt_irrefl _)

/-! ## Departure charges across the upgrade -/

/-- Each departure charge of a run ends at its epoch, unless the run crosses the upgrade to PQ.

At the run's end its validator exits at the charge's epoch.

Otherwise the upgrade lowered the exit to `PQ_FORK_EPOCH`, from after it.

Only a run that starts before PQ and ends from PQ lowers one. -/
theorem Run.departureCharge_endpoint {x y : ForkedBeaconState preset}
    (run : Run config checks x y) {c : DepartureCharge} (member : c ∈ run.departureCharges) :
    ∃ w, y.state.validators.data[c.index]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (w.exitEpoch.toNat = c.epoch ∨
        (x.fork < .pq ∧ .pq ≤ y.fork ∧ config.PQ_FORK_EPOCH.toNat < c.epoch ∧
          w.exitEpoch = config.PQ_FORK_EPOCH)) := by
  induction run with
  | nil => simp [Run.departureCharges] at member
  | @snoc middle last pre step ih =>
    have forkPre := fork_le_of_chainSteps pre.chainSteps
    have forkStep := step.chainStep.fork_le
    rcases List.mem_append.mp member with early | late
    · obtain ⟨u, found, assigned, epoch⟩ := ih early
      obtain ⟨w, read, life⟩ :=
        (RegistryLifecycleTo.chainStep step.chainStep).validators _ u found
      refine ⟨w, read, ?_⟩
      by_cases crossing : middle.fork < .pq ∧ .pq ≤ last.fork
      · rcases life.exitEpoch assigned with kept | ⟨late, lowered⟩
        · rw [kept]
          refine ⟨assigned, ?_⟩
          rcases epoch with same | ⟨xEarly, -, past, fell⟩
          · exact .inl same
          · exact .inr ⟨xEarly, crossing.2, past, fell⟩
        · have notFar : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
            rw [lowered]
            intro far
            have := UInt64.lt_iff_toNat_lt.mp late
            have bounded := u.exitEpoch.toNat_lt
            rw [far] at this
            change (2 ^ 64 - 1 : Nat) < _ at this
            omega
          refine ⟨notFar, ?_⟩
          rcases epoch with same | ⟨-, -, -, fell⟩
          · exact .inr ⟨Nat.lt_of_le_of_lt forkPre crossing.1, crossing.2,
              same ▸ UInt64.lt_iff_toNat_lt.mp late, lowered⟩
          · exact absurd (fell ▸ late) (UInt64.lt_irrefl _)
      · -- A step that does not cross the upgrade keeps each assigned exit.
        have life' : RegistryLifecycle middle.state last.state := by
          by_cases pq : .pq ≤ middle.fork
          · exact (Run.nil.snoc step).registryLifecycle_of_pq pq
          · exact (Run.nil.snoc step).registryLifecycle
              (Nat.lt_of_not_le fun late => crossing ⟨Nat.lt_of_not_le pq, late⟩)
        obtain ⟨w', read', kept⟩ := life'.validators _ u found
        obtain rfl := Option.some.inj (read'.symm.trans read)
        rw [kept.exitEpoch assigned]
        refine ⟨assigned, ?_⟩
        rcases epoch with same | ⟨xEarly, middleLate, past, fell⟩
        · exact .inl same
        · exact .inr ⟨xEarly, Nat.le_trans middleLate forkStep, past, fell⟩
    · -- The last step assigns the exit, at the charge's epoch.
      obtain ⟨⟨v, i⟩, -, found⟩ := List.mem_filterMap.mp late
      dsimp only at found
      split at found
      · cases found
      · rename_i next read
        split at found
        · rename_i fresh
          cases found
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at fresh
          exact ⟨next, read, fresh.2, .inl rfl⟩
        · cases found

/-- Each departure charge of `i` on the run ends at its epoch: `i` exits there at the run's end. -/
def Run.ChargesExact {x y : ForkedBeaconState preset} (run : Run config checks x y) (i : Nat) :
    Prop :=
  ∀ c ∈ run.departureCharges, c.index = i →
    ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch.toNat = c.epoch

/-- A run that does not cross the upgrade to PQ ends each charge at its epoch. -/
theorem Run.chargesExact_of_noCrossing {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (noCrossing : y.fork < .pq ∨ .pq ≤ x.fork) (i : Nat) :
    run.ChargesExact i := fun c member index => by
  obtain ⟨w, read, -, epoch⟩ := run.departureCharge_endpoint member
  rw [index] at read
  refine ⟨w, read, epoch.resolve_right fun ⟨early, late, _⟩ => ?_⟩
  rcases noCrossing with before | pq
  · exact absurd late (Nat.not_le_of_lt before)
  · exact absurd pq (Nat.not_le_of_lt early)

/-- A validator active at a PQ state `R` of the run has each charge end at its epoch.

A charge before `R` is not lowered, since a lowered exit is at most the epoch of `R`.

A charge after `R` is inside PQ, where each assigned exit is kept.

`Run.pqForkEpoch_le` gives `reached` for a state reached from genesis. -/
theorem Run.chargesExact_of_active {x R y : ForkedBeaconState preset}
    (front : Run config checks x R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (reached : config.PQ_FORK_EPOCH ≤ getCurrentEpoch R.state) {i : Nat}
    (active : ∃ u, R.state.validators.data[i]? = some u ∧
      isActiveValidator u (getCurrentEpoch R.state) = true) :
    (front.append seg).ChargesExact i := fun c member index => by
  rw [Run.departureCharges_append] at member
  rcases List.mem_append.mp member with early | late
  · obtain ⟨u, read, assigned, epoch⟩ := front.departureCharge_endpoint early
    rw [index] at read
    obtain ⟨u', atR, isActive⟩ := active
    obtain rfl : u = u' := Option.some.inj (read.symm.trans atR)
    -- A lowered exit is at most the epoch of `R`, where the validator is active.
    have atEpoch : u.exitEpoch.toNat = c.epoch := epoch.resolve_right fun ⟨_, _, _, fell⟩ => by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, fell] at isActive
      exact absurd (UInt64.lt_of_le_of_lt reached isActive.2) (UInt64.lt_irrefl _)
    obtain ⟨w, final, kept⟩ := (seg.registryLifecycle_of_pq pq).validators i u atR
    exact ⟨w, final, by rw [kept.exitEpoch assigned]; exact atEpoch⟩
  · exact seg.chargesExact_of_noCrossing (.inr pq) i c late index

/-! ## The exits the upgrade lowers -/

/-- A control: the upgrade lowers an unregistered validator's assigned exit to the upgrade epoch.

The exit was booked at epoch 10, and the upgrade at epoch 5 makes it 5.

`Run.ChargesExact` fails for such a validator, so the readers keep `noCrossing` for it. -/
theorem upgradePqValidator_lowers_control (v : Validator) (booked : v.exitEpoch = 10) :
    ∃ w, upgradePqValidator 5 256 false v = .ok w ∧ w.exitEpoch = 5 := by
  unfold upgradePqValidator
  cases v.slashed <;>
    simp [liftAccessor, liftArith, addChecked, Except.mapError, bind, Except.bind, pure,
      Except.pure, booked] <;> decide

end EthLib.Consensus
