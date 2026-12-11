module

public import EthLib.Consensus.Proofs.Transition.ReplaceAttestingValidator
public import EthLib.Consensus.Transition.EpochUpdates
public import EthLib.Consensus.Transition.PqDeposits
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Time
import Batteries.Data.UInt

/-!
# Proofs: the validator writes of the PQ seat updates

From PQ the registry stage writes validators in three new ways.

A seat booking activates a validator not yet activated, at an epoch past the lookahead.

An unseated entrant exits, and it has no activation epoch.

The seat updates write validators only as seat bookings do.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- A seat booking writes at most the activation epoch of its validator, and only from
`FAR_FUTURE_EPOCH` to the booked epoch.

The booked epoch is at least the current epoch plus one plus `MAX_SEED_LOOKAHEAD`. -/
theorem moveToAttestingSet_activation {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {effectiveBalance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config s pq index effectiveBalance = .ok (t, epoch)) :
    (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ epoch.toNat ∧
      t.slot = s.slot ∧ t.validators.data.size = s.validators.data.size ∧
      ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
        ∃ w, t.validators.data[i]? = some w ∧ { w with activationEpoch := v.activationEpoch } = v ∧
          (w.activationEpoch = v.activationEpoch ∨
            v.activationEpoch = FAR_FUTURE_EPOCH ∧ w.activationEpoch = epoch) := by
  unfold moveToAttestingSet at computed
  obtain ⟨⟨churned, booked⟩, churnOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnOk
  simp only [ConsolidationChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have first := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  have later := (churnQueue_spend run.placed).1
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  have bound : (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ run.epoch.toNat :=
    by omega
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
  split at rest
  · rename_i far
    obtain ⟨u, set, done⟩ := bind_ok_iff.mp rest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have at_ : s.validators.data[index.toNat]? = some v := getValidator_eq_ok_iff.mp found
    refine ⟨bound, rfl, by simp [BeaconState.putValidator], fun i x read => ?_⟩
    by_cases same : i = index.toNat
    · subst same
      rw [at_] at read
      cases read
      refine ⟨{ v with activationEpoch := run.epoch }, ?_, rfl, .inr ⟨?_, rfl⟩⟩
      · simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside]
      · simpa using far
    · refine ⟨x, ?_, rfl, .inl rfl⟩
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, Ne.symm same, ↓reduceIte]
      exact read
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨bound, rfl, rfl, fun i x read => ⟨x, read, rfl, .inl rfl⟩⟩

/-- Each validator after the step is the one before it, or one with no activation epoch whose
exit and withdrawable epochs changed. -/
def UnactivatedExits (s t : BeaconState preset fork) : Prop :=
  t.validators.data.size = s.validators.data.size ∧
    ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
        (w = v ∨ v.activationEpoch = FAR_FUTURE_EPOCH ∧
          w = { v with exitEpoch := w.exitEpoch, withdrawableEpoch := w.withdrawableEpoch })

theorem UnactivatedExits.refl (s : BeaconState preset fork) : UnactivatedExits s s :=
  ⟨rfl, fun _ v read => ⟨v, read, rfl, .inl rfl⟩⟩

theorem UnactivatedExits.trans {s m t : BeaconState preset fork} (one : UnactivatedExits s m)
    (two : UnactivatedExits m t) : UnactivatedExits s t := by
  refine ⟨two.1.trans one.1, fun i v read => ?_⟩
  obtain ⟨w, mid, act, wv⟩ := one.2 i v read
  obtain ⟨u, last, act', uw⟩ := two.2 i w mid
  refine ⟨u, last, act'.trans act, ?_⟩
  rcases wv with rfl | ⟨far, wEq⟩
  · exact uw
  rcases uw with rfl | ⟨_, uEq⟩
  · exact .inr ⟨far, wEq⟩
  · refine .inr ⟨far, ?_⟩
    rw [uEq, wEq]

/-- The unseated entrants exit, and each has no activation epoch.

So the step changes no validator that has an activation epoch. -/
theorem exitUnseatedEntrants_unactivated {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : exitUnseatedEntrants config s pq = .ok t) : UnactivatedExits s t := by
  unfold exitUnseatedEntrants at computed
  refine foldlM_ok_invariant (UnactivatedExits s) (fun acc position next held step => ?_)
    (.refl _) computed
  refine held.trans ?_
  obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
  have at_ := getValidatorAt_eq_ok_iff.mp found
  -- The exit of one position: the validator there, with its activation still `FAR`.
  have exit : ∀ (never : v.activationEpoch = FAR_FUTURE_EPOCH) (w : Epoch)
      (u : BeaconState preset fork),
      acc.setValidatorAt position
          { v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w } = .ok u →
        UnactivatedExits acc u := by
    intro never w u set
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    refine ⟨by simp [BeaconState.putValidator], fun i x read => ?_⟩
    by_cases same : i = position
    · subst same
      rw [at_] at read
      cases read
      exact ⟨{ v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w },
        by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside], rfl,
        .inr ⟨never, rfl⟩⟩
    · refine ⟨x, ?_, rfl, .inl rfl⟩
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, Ne.symm same, ↓reduceIte]
      exact read
  simp only [bind, Except.bind, pure, Except.pure] at step
  -- A validator already exiting is kept; an entrant exits only with its activation `FAR`.
  repeat' split at step
  all_goals first
    | (cases step; exact .refl _)
    | (cases step; done)
    | skip
  · exact exit (beq_iff_eq.mp ‹(v.activationEpoch == FAR_FUTURE_EPOCH) = true›) _ _ step
  · have chosen := ‹(false || isEligibleForActivation acc v) = true›
    simp only [Bool.false_or, isEligibleForActivation, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at chosen
    exact absurd (beq_iff_eq.mpr chosen.2) ‹¬(v.activationEpoch == FAR_FUTURE_EPOCH) = true›

/-! ## The seat updates of an epoch -/

/-- The step keeps the slot and the registry size, and changes a validator at most in its
activation epoch, from `FAR_FUTURE_EPOCH` to an epoch at least `bound`. -/
def SeatBooked (bound : Nat) (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ t.validators.data.size = s.validators.data.size ∧
    ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧ { w with activationEpoch := v.activationEpoch } = v ∧
        (w.activationEpoch = v.activationEpoch ∨
          v.activationEpoch = FAR_FUTURE_EPOCH ∧ bound ≤ w.activationEpoch.toNat)

theorem SeatBooked.refl (bound : Nat) (s : BeaconState preset fork) : SeatBooked bound s s :=
  ⟨rfl, rfl, fun _ v read => ⟨v, read, rfl, .inl rfl⟩⟩

theorem SeatBooked.trans {bound : Nat} {s m t : BeaconState preset fork}
    (one : SeatBooked bound s m) (two : SeatBooked bound m t) : SeatBooked bound s t := by
  refine ⟨two.1.trans one.1, two.2.1.trans one.2.1, fun i v read => ?_⟩
  obtain ⟨w, mid, wv, wa⟩ := one.2.2 i v read
  obtain ⟨u, last, uw, ua⟩ := two.2.2 i w mid
  refine ⟨u, last, ?_, ?_⟩
  · rw [← wv]
    cases u; cases w; simp_all
  · rcases wa with same | ⟨far, low⟩ <;> rcases ua with same' | ⟨far', low'⟩
    · exact .inl (same'.trans same)
    · exact .inr ⟨same ▸ far', low'⟩
    · exact .inr ⟨far, same' ▸ low⟩
    · exact .inr ⟨far, low'⟩

private theorem seatBooked_moveToAttestingSet {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {effectiveBalance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config s pq index effectiveBalance = .ok (t, epoch)) :
    SeatBooked ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) s t := by
  obtain ⟨bound, slot, size, each⟩ := moveToAttestingSet_activation computed
  refine ⟨slot, size, fun i v read => ?_⟩
  obtain ⟨w, later, rest, change⟩ := each i v read
  refine ⟨w, later, rest, ?_⟩
  rcases change with same | ⟨far, booked⟩
  · exact .inl same
  · exact .inr ⟨far, booked ▸ bound⟩

/-- A replacement writes validators only as the booking of the entering validator does.

It also moves the attester exit epoch of the replaced validator's record, which no validator
holds. -/
private theorem seatBooked_replaceAttestingValidator {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {replaced index : ValidatorIndex} {effectiveBalance : Gwei}
    (computed : replaceAttestingValidator config s pq replaced index effectiveBalance = .ok t) :
    SeatBooked ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) s t := by
  rw [replaceAttestingValidator_eq] at computed
  obtain ⟨⟨moved, _⟩, movedOk, rest⟩ := bind_ok_iff.mp computed
  have first := seatBooked_moveToAttestingSet movedOk
  dsimp only at rest
  split at rest
  · split at rest
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact first.trans ⟨rfl, rfl, fun _ v read => ⟨v, read, rfl, .inl rfl⟩⟩
    · cases rest
  · cases rest

/-- From PQ, the seat updates write validators only as seat bookings do: each changes at most its
activation epoch, from `FAR_FUTURE_EPOCH` to an epoch at least the current epoch plus one plus
`MAX_SEED_LOOKAHEAD`. -/
theorem processSeatUpdates_seatBooked {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (computed : processSeatUpdates config s pq = .ok t) :
    SeatBooked ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) s t := by
  unfold processSeatUpdates at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact .refl _ _
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seated, seatedOk, replacedOk⟩ := bind_ok_iff.mp computed
  -- Each step keeps the slot, so each reads the same current epoch.
  have keep {a b : BeaconState preset fork} (step : SeatBooked
      ((getCurrentEpoch a).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) a b)
      (same : getCurrentEpoch a = getCurrentEpoch s) :
      SeatBooked ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) a b :=
    same ▸ step
  let R := fun a b : BeaconState preset fork =>
    getCurrentEpoch a = getCurrentEpoch s →
      SeatBooked ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) a b
  have lawRefl : ∀ a, R a a := fun _ _ => .refl _ _
  have lawTrans : ∀ {a b c}, R a b → R b c → R a c := fun one two same => by
    have ab := one same
    have bc := two (by unfold getCurrentEpoch at same ⊢; rw [ab.1]; exact same)
    exact ab.trans bc
  have moves := foldlM_ok_rel R lawRefl lawTrans (fun a _ b step same => by
      obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
      obtain ⟨⟨b', _⟩, moved, done⟩ := bind_ok_iff.mp step
      simp only [pure, Except.pure, Except.ok.injEq] at done
      subst done
      exact keep (seatBooked_moveToAttestingSet moved) same) seatedOk
  have replaces := foldlM_ok_rel R lawRefl lawTrans (fun a _ b step same => by
      obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
      exact keep (seatBooked_replaceAttestingValidator step) same) replacedOk
  have first := moves rfl
  exact first.trans (replaces (by unfold getCurrentEpoch; rw [first.1]))

end EthLib.Consensus
