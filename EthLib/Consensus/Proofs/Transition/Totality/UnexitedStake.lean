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
- The pending deposits raise it by at most the churn they take, which with the churn carried over
  is at most the churn available.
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

/-! ## Writes of the registry that do not raise the measure -/

/-- Two registries of the same size, with the same effective balance at each index and an exit
epoch that is not raised. -/
private def Lowers (state after : BeaconState preset fork) : Prop :=
  after.validators.data.size = state.validators.data.size ∧
    ∀ (index : Nat) (validator later : Validator), state.validators.data[index]? = some validator →
      after.validators.data[index]? = some later →
        later.effectiveBalance = validator.effectiveBalance ∧
          later.exitEpoch.toNat ≤ validator.exitEpoch.toNat

/-- Two registries of the same size, with the same effective balance and exit epoch at each
index. -/
private def Keeps (state after : BeaconState preset fork) : Prop :=
  after.validators.data.size = state.validators.data.size ∧
    ∀ (index : Nat) (validator later : Validator), state.validators.data[index]? = some validator →
      after.validators.data[index]? = some later →
        later.effectiveBalance = validator.effectiveBalance ∧ later.exitEpoch = validator.exitEpoch

private theorem Keeps.of_validators {state after : BeaconState preset fork}
    (same : after.validators = state.validators) : Keeps state after :=
  ⟨by rw [same], fun _ _ _ found later => by
    rw [same, found, Option.some.injEq] at later
    exact ⟨by rw [later], by rw [later]⟩⟩

private theorem Keeps.refl (state : BeaconState preset fork) : Keeps state state :=
  Keeps.of_validators rfl

private theorem Keeps.lowers {state after : BeaconState preset fork} (kept : Keeps state after) :
    Lowers state after :=
  ⟨kept.1, fun index validator later found laterFound => by
    obtain ⟨eff, exit⟩ := kept.2 index validator later found laterFound
    exact ⟨eff, by rw [exit]⟩⟩

private theorem Keeps.trans {first second third : BeaconState preset fork}
    (one : Keeps first second) (two : Keeps second third) : Keeps first third := by
  refine ⟨two.1.trans one.1, fun index validator later found laterFound => ?_⟩
  have inside : index < second.validators.data.size := by
    have := (Array.getElem?_eq_some_iff.mp found).1
    have := one.1
    omega
  obtain ⟨e1, x1⟩ := one.2 index validator _ found (Array.getElem?_eq_getElem inside)
  obtain ⟨e2, x2⟩ := two.2 index _ later (Array.getElem?_eq_getElem inside) laterFound
  exact ⟨e2.trans e1, x2.trans x1⟩

private theorem Lowers.trans {first second third : BeaconState preset fork}
    (one : Lowers first second) (two : Lowers second third) : Lowers first third := by
  refine ⟨two.1.trans one.1, fun index validator later found laterFound => ?_⟩
  have inside : index < second.validators.data.size := by
    have := (Array.getElem?_eq_some_iff.mp found).1
    have := one.1
    omega
  obtain ⟨e1, x1⟩ := one.2 index validator _ found (Array.getElem?_eq_getElem inside)
  obtain ⟨e2, x2⟩ := two.2 index _ later (Array.getElem?_eq_getElem inside) laterFound
  exact ⟨e2.trans e1, Nat.le_trans x2 x1⟩

/-- A registry that lowers the other does not raise the measure, at an epoch. -/
private theorem unexitedStake_le_of_lowers {state after : BeaconState preset fork}
    (lowered : Lowers state after) (epoch : Nat) :
    unexitedStake after epoch ≤ unexitedStake state epoch := by
  unfold unexitedStake
  have bound := unexited_sum_le_add_rise epoch state.validators.data.toList
    after.validators.data.toList (by simpa using lowered.1) (fun pair member late => by
      obtain ⟨index, found, later⟩ := exists_index_of_mem_zip member
      simp only [Array.getElem?_toList] at found later
      exact Nat.lt_of_lt_of_le late (lowered.2 index pair.1 pair.2 found later).2)
  rw [rise_sum_eq_zero epoch _ (fun pair member => by
    obtain ⟨index, found, later⟩ := exists_index_of_mem_zip member
    simp only [Array.getElem?_toList] at found later
    rw [(lowered.2 index pair.1 pair.2 found later).1])] at bound
  simpa using bound

/-- A validator read again after a write at a position. -/
private theorem putValidator_getElem? (state : BeaconState preset fork) {position : Nat}
    (inside : position < state.validators.data.size) (validator : Validator) (index : Nat) :
    (state.putValidator position inside validator).validators.data[index]? =
      if position = index then some validator else state.validators.data[index]? := by
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]

/-- A write at a position keeps the measure when it keeps the effective balance and the exit epoch
there. -/
private theorem keeps_setValidatorAt {state after : BeaconState preset fork} {position : Nat}
    {validator current : Validator} (set : state.setValidatorAt position validator = .ok after)
    (found : state.validators.data[position]? = some current)
    (eff : validator.effectiveBalance = current.effectiveBalance)
    (exit : validator.exitEpoch = current.exitEpoch) : Keeps state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨by simp [BeaconState.putValidator], fun index old later oldFound laterFound => ?_⟩
  rw [putValidator_getElem?] at laterFound
  split at laterFound
  · rename_i same
    subst same
    rw [found, Option.some.injEq] at oldFound
    rw [Option.some.injEq] at laterFound
    subst oldFound laterFound
    exact ⟨eff, exit⟩
  · rw [oldFound, Option.some.injEq] at laterFound
    subst laterFound
    exact ⟨rfl, rfl⟩

/-- A write at a position does not raise the measure when it keeps the effective balance there
and does not raise the exit epoch. -/
private theorem lowers_setValidatorAt {state after : BeaconState preset fork} {position : Nat}
    {validator current : Validator} (set : state.setValidatorAt position validator = .ok after)
    (found : state.validators.data[position]? = some current)
    (eff : validator.effectiveBalance = current.effectiveBalance)
    (exit : validator.exitEpoch.toNat ≤ current.exitEpoch.toNat) : Lowers state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨by simp [BeaconState.putValidator], fun index old later oldFound laterFound => ?_⟩
  rw [putValidator_getElem?] at laterFound
  split at laterFound
  · rename_i same
    subst same
    rw [found, Option.some.injEq] at oldFound
    rw [Option.some.injEq] at laterFound
    subst oldFound laterFound
    exact ⟨eff, exit⟩
  · rw [oldFound, Option.some.injEq] at laterFound
    subst laterFound
    exact ⟨rfl, Nat.le_refl _⟩

/-- A write through an index keeps the measure when it keeps the effective balance and the exit
epoch of the validator that it reads there. -/
private theorem keeps_setValidator {state after : BeaconState preset fork} {index : ValidatorIndex}
    {validator current : Validator} (set : state.setValidator index validator = .ok after)
    (found : getValidator state index = .ok current)
    (eff : validator.effectiveBalance = current.effectiveBalance)
    (exit : validator.exitEpoch = current.exitEpoch) : Keeps state after :=
  keeps_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])
    (getValidator_eq_ok_iff.mp found) eff exit

/-- The validator that the search for the smallest replaceable validator returns is in the
registry, at the index it returns. -/
private theorem getSmallestActiveValidatorIndex_found {validators : Array Validator}
    {epoch : Epoch} {old : Validator} {position : Nat}
    (chosen : PqDeposits.getSmallestActiveValidatorIndex validators epoch = some (old, position)) :
    validators[position]? = some old := by
  unfold PqDeposits.getSmallestActiveValidatorIndex at chosen
  -- Every entry that the fold keeps is an entry of the registry.
  have holds : ∀ (entries : List (Validator × Nat)) (start : Option (Validator × Nat)),
      (∀ entry ∈ entries, validators[entry.2]? = some entry.1) →
      (∀ entry, start = some entry → validators[entry.2]? = some entry.1) →
      ∀ entry, entries.foldl (fun best entry =>
          if PqDeposits.replaceable epoch entry.1 then
            match best with
            | none => some entry
            | some (old, _) =>
              if entry.1.effectiveBalance ≤ old.effectiveBalance then some entry else best
          else best) start = some entry → validators[entry.2]? = some entry.1 := by
    intro entries
    induction entries with
    | nil => intro start _ held entry done; exact held entry done
    | cons head rest ih =>
      intro start members held
      rw [List.foldl_cons]
      refine ih _ (fun entry member => members entry (List.mem_cons_of_mem _ member)) ?_
      intro entry kept
      have headFound := members head List.mem_cons_self
      split at kept
      · split at kept
        · cases kept; exact headFound
        · split at kept
          · cases kept; exact headFound
          · exact held entry kept
      · exact held entry kept
  exact holds _ none (fun entry member => by
      have := List.mem_zipIdx_iff_getElem?.mp member
      simpa using this)
    (fun _ none' => by cases none') _ chosen

/-- The move of a validator to the active set writes only its activation epochs. -/
private theorem keeps_moveToActiveValidator {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {perEpoch amount forkEpoch : UInt64}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch state electra index amount forkEpoch =
      .ok (after, epoch)) : Keeps state after := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨_, _, ⟨_, _⟩, _, entrant, entrantOk, written, set, rfl, -⟩ := moved
  -- The booking writes only the churn fields, so the registry is the one of the state.
  have written := keeps_setValidator set entrantOk rfl rfl
  exact written

/-- The schedule of an entrant writes only its activation epochs. -/
private theorem keeps_schedule {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {perEpoch amount forkEpoch : UInt64}
    {path : PqDeposits.Admission} {epoch : Epoch}
    (scheduled : PqDeposits.schedule perEpoch state electra index amount path forkEpoch =
      .ok (after, epoch)) : Keeps state after := by
  unfold PqDeposits.schedule at scheduled
  obtain ⟨⟨moved, _⟩, moveOk, scheduled⟩ := bind_ok_iff.mp scheduled
  have first := keeps_moveToActiveValidator moveOk
  cases path with
  | fromReserve => cases scheduled; exact first
  | newValidator =>
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at scheduled
    obtain ⟨_, found, _, _, _, marked, rfl, -⟩ := scheduled
    exact first.trans (keeps_setValidator marked found rfl rfl)

/-- A replacement writes only activation epochs. -/
private theorem keeps_replaceSmallest {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {perEpoch amount forkEpoch : UInt64}
    {path : PqDeposits.Admission} {won : Bool}
    (run : PqDeposits.replaceSmallest perEpoch state electra index amount path forkEpoch =
      .ok (after, won)) : Keeps state after := by
  unfold PqDeposits.replaceSmallest at run
  split at run
  · cases run; exact Keeps.refl _
  split at run
  · rename_i old position target
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨entered, _⟩, scheduled, _, set, rfl, -⟩ := run
    have first := keeps_schedule scheduled
    -- The replaced validator is the one of the registry at its position.
    have found : state.validators.data[position]? = some old := by
      unfold PqDeposits.replacementTarget at target
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at target
      obtain ⟨⟨smallest, spot⟩, chosen, picked⟩ := target
      split at picked
      · cases picked
        exact getSmallestActiveValidatorIndex_found chosen
      · cases picked
    have inside : position < entered.validators.data.size := by
      have := (Array.getElem?_eq_some_iff.mp found).1
      have := first.1
      omega
    obtain ⟨eff, exit⟩ := first.2 position old _ found (Array.getElem?_eq_getElem inside)
    exact first.trans (keeps_setValidatorAt set (Array.getElem?_eq_getElem inside) eff.symm
      exit.symm)
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, -⟩ := run
    exact Keeps.refl _

/-- A validator added at the end of the registry raises the measure by at most its effective
balance. -/
private theorem unexitedStake_push_le {state after : BeaconState preset fork}
    {validator : Validator}
    (pushed : after.validators.data = state.validators.data.push validator) (epoch : Nat) :
    unexitedStake after epoch ≤ unexitedStake state epoch + validator.effectiveBalance.toNat := by
  unfold unexitedStake
  rw [pushed, Array.toList_push, List.filter_append, List.map_append, List.sum_append]
  apply Nat.add_le_add_left
  by_cases late : epoch < validator.exitEpoch.toNat <;> simp [late]

/-- The validator of a deposit has an effective balance of at most the amount. -/
private theorem effectiveBalance_getValidatorFromDeposit_le (pubkey : Cryptography.Bls.BLSPubkey)
    (credentials : Bytes32) (amount : Gwei) :
    (getValidatorFromDeposit preset fork pubkey credentials amount).effectiveBalance.toNat ≤
      amount.toNat := by
  change (min (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT) _).toNat ≤ amount.toNat
  rw [UInt64.min_def]
  have mod : amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount := Base.Uint64.mod_le _ _
  have sub : (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ amount.toNat :=
    UInt64.le_iff_toNat_le.mp (UInt64.sub_le mod)
  split
  · exact sub
  · rename_i notLe
    exact Nat.le_trans (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp notLe))) sub

/-- A new validator raises the measure by at most the amount of its deposit. -/
private theorem unexitedStake_addValidatorToRegistry_le {state after : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry state pubkey credentials amount = .ok after) (epoch : Nat) :
    unexitedStake after epoch ≤ unexitedStake state epoch + amount.toNat :=
  Nat.le_trans (unexitedStake_push_le (addValidatorToRegistry_validators_eq_push added) epoch)
    (Nat.add_le_add_left (effectiveBalance_getValidatorFromDeposit_le _ _ _) _)

/-- Before PQ, a pending deposit raises the measure by at most its amount. -/
private theorem unexitedStake_applyPendingDeposit_le {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) (epoch : Nat) :
    unexitedStake after epoch ≤ unexitedStake state epoch + deposit.amount.toNat := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨-, added⟩
  · exact Nat.le_add_right _ _
  · rw [unexitedStake, increaseBalance_validators raised]
    exact Nat.le_add_right _ _
  · exact unexitedStake_addValidatorToRegistry_le added epoch

/-- From PQ, a pending deposit raises the measure by at most its amount.

A top-up writes a balance and may book a seat. A new key adds its validator, then books a seat
or starts its exit at once. -/
private theorem unexitedStake_applyPendingDepositPq_le {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after) (epoch : Nat) :
    unexitedStake after epoch ≤ unexitedStake state epoch + deposit.amount.toNat := by
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · -- A top-up credits a balance, then may book a seat, which writes activation epochs.
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, top⟩ := computed
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    have one : Keeps state credited := Keeps.of_validators (increaseBalance_validators credit)
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replace, rfl⟩ := rest
      exact Nat.le_trans
        (unexitedStake_le_of_lowers (one.trans (keeps_replaceSmallest replace)).lowers epoch)
        (Nat.le_add_right _ _)
    · cases rest
      exact Nat.le_trans (unexitedStake_le_of_lowers one.lowers epoch) (Nat.le_add_right _ _)
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
  cases creates
  · cases rest
    exact Nat.le_add_right _ _
  -- A new key adds its validator with the amount.
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexed, added, add, v, read, branch⟩ := rest
  have one := unexitedStake_addValidatorToRegistry_le add epoch
  -- The validator read at the new index is the one just added, which has no exit epoch.
  have far : v.exitEpoch = FAR_FUTURE_EPOCH := by
    obtain ⟨-, position⟩ := getIndexForNewValidator_ok_iff.mp indexed
    have pushed := addValidatorToRegistry_validators_eq_push add
    rw [getValidator_eq_ok_iff, pushed, position, Array.getElem?_push_size,
      Option.some.injEq] at read
    rw [← read]
    rfl
  have refund {u : BeaconState preset fork} (fast : (do
      let w ← liftAccessor (liftArith (Uint64.addChecked (getCurrentEpoch state)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := w })) = .ok u) :
      unexitedStake u epoch ≤ unexitedStake state epoch + deposit.amount.toNat := by
    simp only [bind_ok_iff, liftAccessor_ok] at fast
    obtain ⟨_, _, set⟩ := fast
    -- The exit at once lowers the exit epoch from `FAR_FUTURE_EPOCH`.
    rw [setValidator_eq_setValidatorAt] at set
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have below := (getCurrentEpoch state).toNat_lt
    have lowered := lowers_setValidatorAt set (getValidator_eq_ok_iff.mp read) rfl (by
      show (getCurrentEpoch state).toNat ≤ v.exitEpoch.toNat
      rw [far, farNat]
      omega)
    exact Nat.le_trans (unexitedStake_le_of_lowers lowered epoch) one
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨_, won⟩, replace, finish⟩ := branch
    cases won
    · exact refund finish
    cases finish
    -- The registration of the key writes no validator.
    exact Nat.le_trans (unexitedStake_le_of_lowers (keeps_replaceSmallest replace).lowers epoch) one
  · exact refund branch

/-- Before PQ, a deposit to a key that the registry holds is a top-up, which writes no effective
balance. -/
private theorem unexitedStake_applyPendingDeposit_known {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (known : (state.validators.data.findIdx? (·.pubkey == deposit.pubkey)).isSome)
    (computed : applyPendingDeposit config checks state deposit = .ok after) (epoch : Nat) :
    unexitedStake after epoch ≤ unexitedStake state epoch := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨⟨fresh, -⟩, -⟩
  · exact Nat.le_refl _
  · rw [unexitedStake, increaseBalance_validators raised]
    exact Nat.le_refl _
  · -- A new validator needs a key that no validator has.
    exfalso
    rw [Array.findIdx?_isSome, Array.any_eq_true] at known
    obtain ⟨position, inside, same⟩ := known
    exact fresh (List.mem_map.mpr ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem inside),
      beq_iff_eq.mp same⟩)

/-- From PQ, a deposit to a key that the registry holds is a top-up, which writes a balance and may
book a seat. -/
private theorem unexitedStake_applyPendingDepositPq_known {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {deposit : PendingDeposit}
    (known : (state.validators.data.findIdx? (·.pubkey == deposit.pubkey)).isSome)
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after) (epoch : Nat) :
    unexitedStake after epoch ≤ unexitedStake state epoch := by
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, top⟩ := computed
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    have one : Keeps state credited := Keeps.of_validators (increaseBalance_validators credit)
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replace, rfl⟩ := rest
      exact unexitedStake_le_of_lowers (one.trans (keeps_replaceSmallest replace)).lowers epoch
    · cases rest
      exact unexitedStake_le_of_lowers one.lowers epoch
  · rename_i missing
    exfalso
    obtain ⟨position, found⟩ := Option.isSome_iff_exists.mp known
    exact missing position found

/-- A deposit pass to a withdrawn validator reads a key that the registry holds. -/
private theorem isSome_findIdx_of_withdrawn {state : BeaconState preset fork} {nextEpoch : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {exited : Bool}
    (status : depositTargetStatus state nextEpoch pubkey = .ok (exited, true)) :
    (state.validators.data.findIdx? (·.pubkey == pubkey)).isSome := by
  unfold depositTargetStatus at status
  split at status
  · rename_i found
    rw [found]
    rfl
  · cases status

/-- A pass over the pending deposits raises the measure by at most the churn it takes.

Each deposit that takes churn raises it by at most its amount, a deposit to a withdrawn validator
does not raise it, and a postponed deposit writes nothing. The pass keeps the churn it takes within
the churn available. -/
private theorem passPendingDeposits_rise {config : Config} {checks : SignatureChecks}
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei} {epoch : Nat}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    (counted : ∀ s d t, applyOne s d = .ok t →
      unexitedStake t epoch ≤ unexitedStake s epoch + d.amount.toNat)
    (toppedUp : ∀ s d t, (s.validators.data.findIdx? (·.pubkey == d.pubkey)).isSome →
      applyOne s d = .ok t → unexitedStake t epoch ≤ unexitedStake s epoch) :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits applyOne = .ok pass →
      unexitedStake pass.1.state epoch + processed.toNat ≤
          unexitedStake state epoch + pass.1.processed.toNat ∧
        (processed ≤ available → pass.1.processed ≤ available)
  | [], _, _, _, _, _, computed => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨Nat.le_refl _, id⟩
  | deposit :: rest, state, processed, count, postponed, pass, computed => by
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
      exact ⟨Nat.le_refl _, id⟩
    split at computed
    · cases computed
    rename_i targetStatus status
    obtain ⟨exited, withdrawn⟩ := targetStatus
    rw [liftAccessor_ok] at status
    dsimp only at computed
    split at computed
    · -- A withdrawn validator is topped up, outside the churn.
      rename_i isWithdrawn
      subst isWithdrawn
      split at computed
      · cases computed
      rename_i next step
      split at computed
      · cases computed
      rename_i inner more
      cases computed
      dsimp only
      have ih := passPendingDeposits_rise counted toppedUp more
      have top := toppedUp state deposit next (isSome_findIdx_of_withdrawn status) step
      exact ⟨by have := ih.1; omega, ih.2⟩
    split at computed
    · -- A deposit to a validator that exits is postponed.
      split at computed
      · cases computed
      rename_i inner more
      cases computed
      dsimp only
      exact passPendingDeposits_rise counted toppedUp more
    -- Any other deposit takes its amount of churn.
    split at computed
    · cases computed
    rename_i total added
    rw [liftAccessor_ok, liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff] at added
    split at computed
    · cases computed
      exact ⟨Nat.le_refl _, id⟩
    rename_i fits
    split at computed
    · cases computed
    rename_i next step
    split at computed
    · cases computed
    rename_i inner more
    cases computed
    dsimp only
    have ih := passPendingDeposits_rise counted toppedUp more
    have one := counted state deposit next step
    have within : total ≤ available := UInt64.not_lt.mp fits
    exact ⟨by have := ih.1; have := added.2; omega, fun _ => ih.2 within⟩

/-- The pending deposits of an epoch raise the stake that has not exited by at most the churn that
they take.

That churn, plus the churn that carries over to the next epoch, is at most the churn carried in
plus the churn of deposits of the epoch.

A deposit that takes churn raises the stake by at most its amount. A deposit to a withdrawn
validator is a top-up, which writes no effective balance, and a postponed deposit writes nothing. -/
theorem unexitedStake_processPendingDepositsAtFork_le {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after)
    (epoch : Nat) :
    ∃ (churn : Gwei) (processed : Nat), depositChurnLimit config state = .ok churn ∧
      processed + (after.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + churn.toNat ∧
      unexitedStake after epoch ≤ unexitedStake state epoch + processed := by
  -- A pass with an applicator that raises the measure by at most each amount, and not at all for a
  -- known key.
  have pass : ∀ {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)},
      (∀ s d t, applyOne s d = .ok t → unexitedStake t epoch ≤ unexitedStake s epoch +
        d.amount.toNat) →
      (∀ s d t, (s.validators.data.findIdx? (·.pubkey == d.pubkey)).isSome →
        applyOne s d = .ok t → unexitedStake t epoch ≤ unexitedStake s epoch) →
      processPendingDeposits config checks state electra applyOne = .ok after →
      ∃ (churn : Gwei) (processed : Nat), depositChurnLimit config state = .ok churn ∧
        processed + (after.depositBalanceToConsume electra).toNat ≤
          (state.depositBalanceToConsume electra).toNat + churn.toNat ∧
        unexitedStake after epoch ≤ unexitedStake state epoch + processed := by
    intro applyOne counted toppedUp done
    unfold processPendingDeposits at done
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at done
    obtain ⟨_, -, churn, churnOk, available, availableOk, _, -, pass, passed, carriedOk⟩ := done
    rw [Uint64.addChecked_ok_iff] at availableOk
    have rise := passPendingDeposits_rise counted toppedUp passed
    have within := UInt64.le_iff_toNat_le.mp (rise.2 UInt64.zero_le)
    have risen : unexitedStake pass.1.state epoch ≤
        unexitedStake state epoch + pass.1.processed.toNat := by
      simpa using rise.1
    refine ⟨churn, pass.1.processed.toNat, churnOk, ?_⟩
    split at carriedOk
    · -- With the churn reached, the churn not taken carries over.
      obtain ⟨carried, carriedIs, finished⟩ := bind_ok_iff.mp carriedOk
      simp only [pure, Except.pure, Except.ok.injEq] at finished
      subst finished
      rw [liftAccessor_ok, mapError_ok_iff, Uint64.subChecked_ok_iff] at carriedIs
      exact ⟨by dsimp only; have := carriedIs.2; omega, risen⟩
    · -- Else none carries over.
      obtain ⟨carried, carriedIs, finished⟩ := bind_ok_iff.mp carriedOk
      simp only [pure, Except.pure, Except.ok.injEq] at carriedIs finished
      subst finished carriedIs
      exact ⟨by dsimp only; simp; omega, risen⟩
  unfold processPendingDepositsAtFork at computed
  split at computed
  · exact pass (fun _ _ _ ok => unexitedStake_applyPendingDepositPq_le ok epoch)
      (fun _ _ _ known ok => unexitedStake_applyPendingDepositPq_known known ok epoch) computed
  · exact pass (fun _ _ _ ok => unexitedStake_applyPendingDeposit_le ok epoch)
      (fun _ _ _ known ok => unexitedStake_applyPendingDeposit_known known ok epoch) computed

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
