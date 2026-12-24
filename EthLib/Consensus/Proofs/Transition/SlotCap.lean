module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: a PQ slot keeps each existing validator's stored maximum

A deposit can set a maximum at a new position only.

`Run.maxEffectiveBalance_eq` states the same for a run from Izar.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {fork : Fork} {s m t : BeaconState preset fork}

private def StoredKept (s t : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ w.maxEffectiveBalance = v.maxEffectiveBalance

private theorem StoredKept.same (eq : t.validators = s.validators) : StoredKept s t :=
  fun _ v found => ⟨v, by rw [eq]; exact found, rfl⟩

private theorem StoredKept.trans (one : StoredKept s m) (two : StoredKept m t) :
    StoredKept s t := by
  intro i v found
  obtain ⟨w, read, first⟩ := one i v found
  obtain ⟨u, last, second⟩ := two i w read
  exact ⟨u, last, second.trans first⟩

private theorem StoredKept.write {j : Nat} {old new : Validator}
    (read : s.validators.data[j]? = some old) (written : s.setValidatorAt j new = .ok t)
    (same : new.maxEffectiveBalance = old.maxEffectiveBalance) : StoredKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok written
  intro i v found
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · subst i
    cases Option.some.inj (read.symm.trans found)
    exact ⟨_, rfl, same⟩
  · exact ⟨_, found, rfl⟩

private theorem StoredKept.entry {epoch : Epoch} {j : Nat}
    (ok : updateRegistryEntryElectra config epoch s j = .ok t) : StoredKept s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, read, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact .write (getValidatorAt_eq_ok_iff.mp read) set rfl
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exit⟩ := ok
    obtain ⟨w, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok exit
    · exact .same rfl
    have eq := (exitEpochAndUpdateChurnAtFork_validators queue).1
    rw [setValidator_eq_setValidatorAt] at set
    exact (StoredKept.same eq).trans (.write (by rw [eq]; exact getValidator_eq_ok_iff.mp found)
      set (old := w) rfl)
  split at ok
  · exact .write (getValidatorAt_eq_ok_iff.mp read) (liftAccessor_ok.mp ok) rfl
  · cases ok; exact .same rfl

private theorem StoredKept.deposit {d : PendingDeposit}
    (ok : applyPendingDeposit config checks s d = .ok t) : StoredKept s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨-, added, add, rest⟩
  · exact .same rfl
  · exact .same (increaseBalance_validators raised)
  intro i v found
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have read : added.validators.data[i]? = some v := by
    simp [addValidatorToRegistry_validators_eq_push add, Array.getElem?_push,
      Nat.ne_of_lt inside, found]
  refine ⟨v, ?_, rfl⟩
  rcases rest with rfl | ⟨index, _, _, -, position, -, -, written⟩
  · exact read
  obtain ⟨_, rfl⟩ := setValidator_ok written
  simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    show index.toNat ≠ i by omega, read]

private theorem StoredKept.epoch (pq : .pq ≤ fork)
    (ok : processEpoch config checks s = .ok t) : StoredKept s t := by
  apply (processEpoch_trace ok).transport StoredKept (fun _ => .same rfl) (fun a b => a.trans b)
  intro k _ u w step
  have edge := EpochStage.action_cases.mp step
  cases k
  case registry =>
    exact processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) pq)
      (StoredKept u) (fun _ _ _ _ _ pre one => pre.trans (.entry one)) (.same rfl) edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_of StoredKept (fun _ => .same rfl) (fun a b => a.trans b)
        (fun one => .deposit one) (fun _ _ _ => .same rfl) edge
    · subst edge; exact .same rfl
  case pendingConsolidations =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · intro i v found
      obtain ⟨later, read, same⟩ := (processPendingConsolidations_kept edge).1.lookup found
      have eq := congrArg Validator.maxEffectiveBalance same
      exact ⟨later, read, eq⟩
    · subst edge; exact .same rfl
  case effectiveBalances =>
    intro i v found
    obtain ⟨_, _, _, _, _, read, -⟩ :=
      (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok edge).2 i v found
    exact ⟨_, read, rfl⟩
  all_goals exact .same (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩)

/-- A slot at PQ keeps the withdrawal maximum, including across an epoch boundary. -/
theorem slot_max_eq (pq : .pq ≤ fork) (ok : advanceSlot config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset fork w =
        maxEffectiveBalanceAtFork preset fork v := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, _, _, cache, _, epoch⟩ := run
  obtain ⟨_, rfl⟩ := processSlot_ok cache
  rcases processEpochIfLastSlot_cases epoch with ⟨-, processed⟩ | ⟨-, rfl⟩
  · obtain ⟨w, read, same⟩ := StoredKept.epoch pq processed i v found
    have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
    exact ⟨w, read, by simp [maxEffectiveBalanceAtFork, izar, same]⟩
  · exact ⟨v, found, rfl⟩

end EthLib.Consensus.StakeFall
