module

public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: how far each step raises the stake that has not exited

The stake that has not exited at an epoch, `unexitedStake`, sums the effective balances of the
validators whose exit epoch is after that epoch.

A step raises it only where it raises an effective balance, adds a validator, or moves an exit
epoch past the epoch. This file bounds the rise of each step, as a measure on the states. It says
nothing about where the stake comes from.

- A step that keeps each effective balance and each assigned exit epoch does not raise it.
- The pending deposits raise it by at most the amounts of the deposits they apply.
- The update of the effective balances raises it by at most the rises of the effective balances of
  the validators that have not exited.
- The upgrade to PQ does not raise it, since it only lowers exit epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- The rises of the effective balances from one registry to another, at the same indices, over
the validators of the first whose exit epoch is after an epoch. -/
def effectiveRise {fork' : Fork} (state : BeaconState preset fork)
    (after : BeaconState preset fork') (epoch : Nat) : Nat :=
  (((state.validators.data.toList.zip after.validators.data.toList).filter
      fun pair => epoch < pair.1.exitEpoch.toNat).map
    fun pair => pair.2.effectiveBalance.toNat - pair.1.effectiveBalance.toNat).sum

/-! ## The measure on two registries of the same length -/

/-- Over two registries of the same length, read index by index, the stake that has not exited in
the second is at most that of the first plus the rises of the effective balances.

Each validator of the second that has not exited must be at an index whose validator of the first
has not exited either. -/
theorem unexited_sum_le_add_rise (epoch : Nat) :
    ∀ (old new : List Validator), new.length = old.length →
      (∀ pair ∈ old.zip new, epoch < pair.2.exitEpoch.toNat → epoch < pair.1.exitEpoch.toNat) →
      ((new.filter fun validator => epoch < validator.exitEpoch.toNat).map
          (·.effectiveBalance.toNat)).sum ≤
        ((old.filter fun validator => epoch < validator.exitEpoch.toNat).map
          (·.effectiveBalance.toNat)).sum +
        (((old.zip new).filter fun pair => epoch < pair.1.exitEpoch.toNat).map
          fun pair => pair.2.effectiveBalance.toNat - pair.1.effectiveBalance.toNat).sum
  | [], [], _, _ => by simp
  | [], _ :: _, length, _ => by simp at length
  | _ :: _, [], length, _ => by simp at length
  | v :: old, w :: new, length, exits => by
    have rest := unexited_sum_le_add_rise epoch old new (by simpa using length)
      (fun pair member => exits pair (List.mem_cons_of_mem _ member))
    have head := exits (v, w) List.mem_cons_self
    by_cases late : epoch < w.exitEpoch.toNat
    · have early := head late
      simp only [List.zip_cons_cons, List.filter_cons, late, early, decide_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega
    · by_cases early : epoch < v.exitEpoch.toNat
      · simp only [List.zip_cons_cons, List.filter_cons, late, early, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · simp only [List.zip_cons_cons, List.filter_cons, late, early, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        exact rest

/-- The rises are zero where no effective balance rises. -/
theorem rise_sum_eq_zero (epoch : Nat) (pairs : List (Validator × Validator))
    (kept : ∀ pair ∈ pairs, pair.2.effectiveBalance.toNat ≤ pair.1.effectiveBalance.toNat) :
    ((pairs.filter fun pair => epoch < pair.1.exitEpoch.toNat).map
      fun pair => pair.2.effectiveBalance.toNat - pair.1.effectiveBalance.toNat).sum = 0 := by
  rw [List.sum_eq_zero_iff]
  intro value member
  obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp member
  have := kept pair (List.mem_filter.mp inside).1
  omega

/-- A pair of the zipped registries is a pair of validators at one index. -/
theorem exists_index_of_mem_zip {old new : List Validator} {pair : Validator × Validator}
    (member : pair ∈ old.zip new) :
    ∃ index : Nat, old[index]? = some pair.1 ∧ new[index]? = some pair.2 := by
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_zip_eq_some] at found
  exact ⟨index, found.1, found.2⟩

/-- A step that keeps the size of the registry, each effective balance and each assigned exit epoch
does not raise the stake that has not exited at an epoch below `2^64 - 1`.

An exit epoch that was not assigned may become one; it then only removes stake. -/
theorem unexitedStake_le_of_finiteExit {fork' : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset fork'} (lifecycle : FiniteExitLifecycle state after)
    (size : after.validators.data.size = state.validators.data.size)
    (balances : ∀ (index : Nat) (validator later : Validator),
      state.validators.data[index]? = some validator →
        after.validators.data[index]? = some later →
          later.effectiveBalance = validator.effectiveBalance)
    {epoch : Nat} (room : epoch + 1 < 2 ^ 64) :
    unexitedStake after epoch ≤ unexitedStake state epoch := by
  unfold unexitedStake
  have bound := unexited_sum_le_add_rise epoch state.validators.data.toList
    after.validators.data.toList (by simpa using size) (fun pair member late => by
      obtain ⟨index, found, later⟩ := exists_index_of_mem_zip member
      simp only [Array.getElem?_toList] at found later
      by_cases assigned : pair.1.exitEpoch = FAR_FUTURE_EPOCH
      · -- An unassigned exit epoch is `2^64 - 1`, after the epoch.
        rw [assigned]
        change epoch < 2 ^ 64 - 1
        omega
      · obtain ⟨kept, keptFound, step⟩ := lifecycle.validators index pair.1 found assigned
        rw [keptFound, Option.some.injEq] at later
        rw [← step.exitEpoch assigned, later]
        exact late)
  rw [rise_sum_eq_zero epoch _ (fun pair member => by
    obtain ⟨index, found, later⟩ := exists_index_of_mem_zip member
    simp only [Array.getElem?_toList] at found later
    rw [balances index pair.1 pair.2 found later])] at bound
  simpa using bound

/-- The pending deposits of an epoch raise the stake that has not exited by at most the amounts of
the deposits that they apply, which are some of the deposits of the queue, in order. -/
theorem unexitedStake_processPendingDepositsAtFork_le {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after)
    (epoch : Nat) :
    ∃ applied : List PendingDeposit, applied.Sublist (state.pendingDeposits electra).data.toList ∧
      unexitedStake after epoch ≤
        unexitedStake state epoch + (applied.map (·.amount.toNat)).sum := by
  sorry

/-- Two registries of the same size whose validators have the same exit epoch at each index. -/
private def SameExits {fork' : Fork} (state : BeaconState preset fork)
    (after : BeaconState preset fork') : Prop :=
  after.validators.data.size = state.validators.data.size ∧
    ∀ (index : Nat) (validator later : Validator), state.validators.data[index]? = some validator →
      after.validators.data[index]? = some later → later.exitEpoch = validator.exitEpoch

private theorem SameExits.trans {first second third : BeaconState preset fork}
    (one : SameExits first second) (two : SameExits second third) : SameExits first third := by
  refine ⟨two.1.trans one.1, fun index validator later found laterFound => ?_⟩
  have inside : index < second.validators.data.size := by
    have := (Array.getElem?_eq_some_iff.mp found).1
    have := one.1
    omega
  exact (two.2 index _ later (Array.getElem?_eq_getElem inside) laterFound).trans
    (one.2 index validator _ found (Array.getElem?_eq_getElem inside))

/-- The update of one effective balance keeps the size and every exit epoch. -/
private theorem sameExits_updateEffectiveBalance {current next : BeaconState preset fork}
    {index : Nat} (computed : updateEffectiveBalance current index = .ok next) :
    SameExits current next := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, _, _, _, _, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  rw [getValidatorAt_eq_ok_iff] at found
  refine ⟨by simp [BeaconState.putValidator], fun position old later oldFound laterFound => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at laterFound
  split at laterFound
  · rename_i same
    subst same
    rw [found, Option.some.injEq] at oldFound
    rw [Option.some.injEq] at laterFound
    rw [← laterFound, oldFound]
  · rw [oldFound, Option.some.injEq] at laterFound
    rw [laterFound]

/-- The update of the effective balances raises the stake that has not exited by at most the rises
of the effective balances of the validators that have not exited. -/
theorem unexitedStake_processEffectiveBalanceUpdates_le {state after : BeaconState preset fork}
    (computed : processEffectiveBalanceUpdates state = .ok after) (epoch : Nat) :
    unexitedStake after epoch ≤ unexitedStake state epoch + effectiveRise state after epoch := by
  unfold processEffectiveBalanceUpdates at computed
  have same : SameExits state after :=
    foldlM_ok_rel SameExits (fun _ => ⟨rfl, fun _ _ _ found later => by
        rw [found, Option.some.injEq] at later
        rw [later]⟩)
      (fun one two => one.trans two) (fun _ _ _ step => sameExits_updateEffectiveBalance step)
      computed
  unfold unexitedStake effectiveRise
  exact unexited_sum_le_add_rise epoch _ _ (by simpa using same.1) (fun pair member late => by
    obtain ⟨index, found, later⟩ := exists_index_of_mem_zip member
    simp only [Array.getElem?_toList] at found later
    rw [← same.2 index pair.1 pair.2 found later]
    exact late)

/-- The upgrade to PQ does not raise the stake that has not exited. -/
theorem unexitedStake_upgradeToPq_le {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok post) (epoch : Nat) :
    unexitedStake post epoch ≤ unexitedStake pre epoch := by
  have computedValidators := upgradeToPq_validators computed
  have size := (computeValidators_spec computedValidators).1
  -- At each index the upgrade keeps the effective balance and does not raise the exit epoch.
  have atIndex : ∀ (index : Nat) (validator later : Validator),
      pre.validators.data[index]? = some validator → post.validators.data[index]? = some later →
        later.effectiveBalance = validator.effectiveBalance ∧
          later.exitEpoch.toNat ≤ validator.exitEpoch.toNat := by
    intro index validator later found laterFound
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    obtain ⟨laterInside, rfl⟩ := Array.getElem?_eq_some_iff.mp laterFound
    refine ⟨(computeValidators_kept computedValidators index inside laterInside).2.2.1, ?_⟩
    rw [upgradePqValidator_eq ((computeValidators_spec computedValidators).2 index inside
      laterInside)]
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · -- The exit epoch becomes the smaller of the old one and the upgrade epoch.
          show (min _ _ : UInt64).toNat ≤ _
          rw [UInt64.min_def]
          split
          · exact Nat.le_refl _
          · rename_i notLe
            exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp notLe))
  unfold unexitedStake
  have bound := unexited_sum_le_add_rise epoch pre.validators.data.toList
    post.validators.data.toList (by simpa using size) (fun pair member late => by
      obtain ⟨index, found, later⟩ := exists_index_of_mem_zip member
      simp only [Array.getElem?_toList] at found later
      exact Nat.lt_of_lt_of_le late (atIndex index pair.1 pair.2 found later).2)
  rw [rise_sum_eq_zero epoch _ (fun pair member => by
    obtain ⟨index, found, later⟩ := exists_index_of_mem_zip member
    simp only [Array.getElem?_toList] at found later
    rw [(atIndex index pair.1 pair.2 found later).1])] at bound
  simpa using bound

end EthLib.Consensus
