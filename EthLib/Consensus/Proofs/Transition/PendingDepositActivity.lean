module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Transition.EpochPending
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Operations

/-!
# Proofs: a PQ pending deposit keeps the active indices of the current epoch

From PQ, one pending deposit keeps the slot and, at every position, activity at the current epoch.

A position past the end of the registry counts as not active.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The slot stays, and so does membership in the active indices at an epoch, at every position. -/
private def SameActive (epoch : Epoch) (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ ForkActiveAt epoch s t

private theorem SameActive.refl (epoch : Epoch) (s : BeaconState preset fork) :
    SameActive epoch s s :=
  ⟨rfl, fun _ => rfl⟩

private theorem SameActive.trans {epoch : Epoch} {s m t : BeaconState preset fork}
    (one : SameActive epoch s m) (two : SameActive epoch m t) : SameActive epoch s t :=
  ⟨two.1.trans one.1, fun p => (two.2 p).trans (one.2 p)⟩

/-- States with the same slot and registry are the same for activity. -/
private theorem SameActive.of_validators {epoch : Epoch} {s t : BeaconState preset fork}
    (slot : t.slot = s.slot) (same : t.validators.data = s.validators.data) :
    SameActive epoch s t :=
  ⟨slot, fun p => by simp only [isActiveAtFork, same]⟩

/-- A validator with no activation epoch is not active, at any epoch. -/
theorem active_false_of_far {v : Validator} {epoch : Epoch}
    (far : v.activationEpoch = FAR_FUTURE_EPOCH) :
    isActiveValidatorAtFork fork v epoch = false := by
  have inactive : isActiveValidator v epoch = false := by
    have bound : v.exitEpoch.toNat < 2 ^ 64 := v.exitEpoch.toNat_lt
    simp only [isActiveValidator, far, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases le : FAR_FUTURE_EPOCH ≤ epoch
    · right
      intro lt
      have h1 := UInt64.le_iff_toNat_le.mp le
      have h2 := UInt64.lt_iff_toNat_lt.mp lt
      change 18446744073709551615 ≤ _ at h1
      omega
    · exact .inl le
  exact inactive

/-- A pending deposit keeps the slot and activity at the current epoch, at every position.

A top-up writes only a balance, and a registration only the registrations.

A new validator joins at the end, where no validator was, and it is not active. -/
theorem applyPendingDeposit_forkActiveAt {s t : BeaconState preset fork} {d : PendingDeposit}
    (run : applyPendingDeposit config checks s d = .ok t) :
    t.slot = s.slot ∧ ForkActiveAt (getCurrentEpoch s) s t :=
  applyPendingDeposit_of (fun a b => SameActive (getCurrentEpoch a) a b)
    (fun a => .refl _ a)
    (fun {a m _} one two => by
      have same : getCurrentEpoch m = getCurrentEpoch a := by
        simp only [getCurrentEpoch, one.1]
      exact one.trans (same ▸ two))
    (fun raised => .of_validators
      (by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised; rfl)
      (congrArg (·.data) (increaseBalance_validators raised)))
    (fun {a b pk wc am} added => by
      have pushed := addValidatorToRegistry_validators_eq_push added
      refine ⟨addValidatorToRegistry_slot added, fun p => ?_⟩
      unfold isActiveAtFork
      rw [pushed, Array.getElem?_push]
      by_cases atEnd : p = a.validators.data.size
      · subst atEnd
        have newInactive {epoch : Epoch} : isActiveValidator
            (getValidatorFromDeposit preset fork pk wc am) epoch =
              false :=
          active_false_of_far (fork := fork) rfl
        simp [newInactive]
      · simp [atEnd])
    (fun _ _ _ _ => .of_validators rfl rfl)
    (fun {r _ _ pk wc am _ _ _} _ added position read _ written => by
      -- From PQ a new validator may exit at once; it still has no activation epoch.
      have pushed := addValidatorToRegistry_validators_eq_push added
      have exited := (exitAtOnce_spec added position read written).1
      refine ⟨setValidator_slot written, fun p => ?_⟩
      unfold isActiveAtFork
      rw [exited, pushed, Array.getElem?_push, Array.getElem?_push]
      by_cases atEnd : p = r.validators.data.size
      · subst atEnd
        have newInactive {epoch : Epoch} : isActiveValidator
            (getValidatorFromDeposit preset fork pk wc am) epoch = false :=
          active_false_of_far (fork := fork) rfl
        have exitInactive {epoch exit withdrawable : Epoch} : isActiveValidator
            { getValidatorFromDeposit preset fork pk wc am with
              exitEpoch := exit, withdrawableEpoch := withdrawable } epoch = false :=
          active_false_of_far (fork := fork) rfl
        simp [newInactive, exitInactive]
      · simp [atEnd])
    run

end EthLib.Consensus
