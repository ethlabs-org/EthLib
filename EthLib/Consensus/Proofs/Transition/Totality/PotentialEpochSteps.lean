module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialSteps
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad

/-!
# Proofs: the steps of an epoch move the supply potential

These steps read the supply potential without the slashed balances, at one epoch.

It is the pending deposits and the shares of the validators.

The rewards raise it by at most their sum, since a share rises by at most the rise of its balance.

From PQ, the reserve rewards raise it by at most the rise of the balances that they credit.

The other steps after the reserve rewards do not raise it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base EpochStage

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The shares of the validators in the supply potential, at an epoch. -/
def shareSum (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((List.range state.validators.data.size).map (potentialShareAt state epoch)).sum

/-- The supply potential without the slashed balances, at an epoch.

It is the pending deposits and the share of each validator. -/
def sharedPotential (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  pendingDepositSum state + shareSum state epoch

/-- The supply potential is the slashed balances and the rest. -/
theorem supplyPotential_eq_shared (state : BeaconState preset fork) (epoch : Nat) :
    supplyPotential state epoch = slashedBalanceSum state + sharedPotential state epoch := by
  rw [supplyPotential_eq, sharedPotential, shareSum, Nat.add_assoc]

/-- The rest reads only the registry, the balances and the queue of pending deposits. -/
theorem readsSupply_shared (epoch : Nat) :
    ReadsSupply (preset := preset) (fork := fork) (sharedPotential · epoch) :=
  fun {a b} validators balances pending => by
    have shares : potentialShareAt b epoch = potentialShareAt a epoch := funext fun j => by
      unfold potentialShareAt
      rw [validators, balances]
    simp only [sharedPotential, shareSum, shares, validators,
      pendingDepositSum_eq_of_pendingDeposits pending]

/-- The deltas at one position raise the rest by at most the reward there. -/
theorem deltasRaise_shared (epoch : Nat) :
    DeltasRaise (preset := preset) (fork := fork) (sharedPotential · epoch) :=
  fun {rewards penalties index state _} computed => by
    obtain ⟨_, inside, fits, rfl⟩ := applyDeltas_eq_ok_iff.mp computed
    have bound := supplyPotential_putBalance state inside
      (Uint64.saturatingSub (state.balances.data[index] + rewards.getD index 0)
        (penalties.getD index 0)) epoch
    rw [Uint64.toNat_saturatingSub, UInt64.toNat_add, Nat.mod_eq_of_lt fits,
      supplyPotential_eq_shared, supplyPotential_eq_shared] at bound
    -- A new balance keeps the slashed balances.
    have same (balance : Gwei) :
        slashedBalanceSum (state.putBalance index inside balance) = slashedBalanceSum state := rfl
    simp only [same] at bound ⊢
    omega

/-- A step that keeps the size of the registry and the queue, and lowers each share. -/
theorem sharedPotential_le_of_shares {a b : BeaconState preset fork} {epoch : Nat}
    (size : b.validators.data.size = a.validators.data.size)
    (pending : b.pendingDeposits = a.pendingDeposits)
    (each : ∀ j < a.validators.data.size, potentialShareAt b epoch j ≤ potentialShareAt a epoch j) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  unfold sharedPotential shareSum
  rw [pendingDepositSum_eq_of_pendingDeposits pending, size]
  exact Nat.add_le_add_left (sum_map_le_sum_map fun j member => each j (List.mem_range.mp member)) _

/-- A share does not rise when the balance falls. -/
theorem potentialShare_mono (validator : Validator) {low high : Nat} (le : low ≤ high)
    (epoch : Nat) : potentialShare validator low epoch ≤ potentialShare validator high epoch := by
  simpa [Nat.sub_eq_zero_of_le le] using potentialShare_le_add validator high low epoch

/-- A record that keeps the flag and the stake, and the exit and withdrawal of an exiting one.

Its withdrawal may move only when it is slashed. -/
theorem potentialShare_le_of_kept {old new : Validator} (slashed : new.slashed = old.slashed)
    (effective : new.effectiveBalance = old.effectiveBalance)
    (exited : old.exitEpoch ≠ FAR_FUTURE_EPOCH → new.exitEpoch = old.exitEpoch ∧
      (new.slashed = true ∨ new.withdrawableEpoch = old.withdrawableEpoch))
    (balance epoch : Nat) :
    potentialShare new balance epoch ≤ potentialShare old balance epoch := by
  by_cases far : old.exitEpoch = FAR_FUTURE_EPOCH
  · exact potentialShare_le_of_far far slashed effective balance epoch
  obtain ⟨exit, flag | withdrawable⟩ := exited far
  · simp [potentialShare, flag]
  · exact Nat.le_of_eq (potentialShare_congr slashed exit withdrawable effective balance epoch)

/-- An effective balance set to at most the balance does not raise the share. -/
theorem potentialShare_setEffective_le (validator : Validator) {effectiveBalance : Gwei}
    {balance : Nat} (below : effectiveBalance.toNat ≤ balance) (epoch : Nat) :
    potentialShare { validator with effectiveBalance } balance epoch ≤
      potentialShare validator balance epoch := by
  unfold potentialShare
  dsimp only
  split
  · exact Nat.zero_le _
  · split <;> omega

/-! ## The steps after the rewards -/

/-- The registry updates do not raise the rest of the supply potential.

An ejection starts an exit, and an activation writes only epochs that no share reads. -/
theorem sharedPotential_processRegistryUpdates {a b : BeaconState preset fork} {epoch : Nat}
    (computed : processRegistryUpdates config a = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  have load := loadKeptLaws.processRegistryUpdates computed
  refine sharedPotential_le_of_shares load.1 load.2 fun j inside => ?_
  have found := Array.getElem?_eq_getElem inside
  obtain ⟨w, read, same⟩ := (processRegistryUpdates_kept computed).1 j _ found
  -- An assigned exit stays, at every fork.
  have life := EpochStage.Edge.finiteExitLifecycle (config := config)
    (checks := SignatureChecks.acceptAll) (k := .registry) computed
  unfold potentialShareAt
  rw [processRegistryUpdates_balances computed, found, read]
  simp only [Option.map_some, Option.getD_some]
  refine potentialShare_le_of_kept same.2.2.2 same.2.1 (fun exiting => ?_) _ epoch
  obtain ⟨w', read', kept⟩ := life.validators j _ found exiting
  rw [read, Option.some.injEq] at read'
  subst read'
  exact ⟨kept.exitEpoch exiting,
    (withdrawableKept_processRegistryUpdates computed j _ _ found read exiting).2⟩

/-- The slashings do not raise the rest of the supply potential, since they only lower balances.
-/
theorem sharedPotential_processSlashings {a b : BeaconState preset fork} {epoch : Nat}
    (computed : processSlashings a = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  have frame := processSlashings_frame computed
  have validators : b.validators = a.validators := by rw [frame]
  have pending : b.pendingDeposits = a.pendingDeposits := by rw [frame]
  refine sharedPotential_le_of_shares (by rw [validators]) pending fun j _ => ?_
  unfold potentialShareAt
  rw [validators]
  cases a.validators.data[j]? with
  | none => exact Nat.le_refl _
  | some validator =>
    simp only [Option.map_some, Option.getD_some]
    cases later : b.balances.data[j]? with
    | none => exact potentialShare_mono validator (Nat.zero_le _) epoch
    | some low =>
      obtain ⟨high, earlier, le⟩ := balanceNotRaised_processSlashings computed j low later
      rw [earlier]
      exact potentialShare_mono validator (UInt64.le_iff_toNat_le.mp le) epoch

/-- The update of the effective balances does not raise the rest of the supply potential.

A new effective balance is the old one, or at most the balance. -/
theorem sharedPotential_processEffectiveBalanceUpdates {a b : BeaconState preset fork}
    {epoch : Nat} (computed : processEffectiveBalanceUpdates a = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  have load := loadKeptLaws.processEffectiveBalanceUpdates computed
  refine sharedPotential_le_of_shares load.1 load.2 fun j inside => ?_
  have found := Array.getElem?_eq_getElem inside
  obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned computed found
  -- At every fork the new effective balance is the old one, or at most the balance.
  obtain ⟨effectiveBalance, read, updated⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap computed found owned
  have choice := updatedEffectiveBalance_eq_or_le updated
  unfold potentialShareAt
  rw [found, read, processEffectiveBalanceUpdates_balances computed, owned]
  simp only [Option.map_some, Option.getD_some]
  rcases choice with same | ⟨below, -⟩
  · rw [same]
  · exact potentialShare_setEffective_le _ (UInt64.le_iff_toNat_le.mp below) epoch

/-- A pending deposit raises the shares by at most its amount.

A deposit to a known validator raises its balance by the amount.

A new validator has a share at most its balance, which is the amount. -/
theorem shareSum_applyPendingDeposit {s t : BeaconState preset fork} {deposit : PendingDeposit}
    {epoch : Nat} (matched : BalancesMatch s)
    (computed : applyPendingDeposit config checks s deposit = .ok t) :
    shareSum t epoch ≤ shareSum s epoch + deposit.amount.toNat := by
  have moved : t.slashings = s.slashings ∧ t.pendingDeposits = s.pendingDeposits ∧
      supplyPotential t epoch ≤ supplyPotential s epoch + deposit.amount.toNat := by
    rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
      ⟨-, _, added, same | ⟨_, _, -, same⟩⟩
    · exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
    · exact (increaseBalance_potential raised epoch).2
    -- From PQ a registration of the key writes only the registrations.
    all_goals
      rw [same]
      exact addValidatorToRegistry_potential matched added epoch
  obtain ⟨slashings, pending, bound⟩ := moved
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at bound
  -- The slashed balances stay, and so does the queue.
  have same : slashedBalanceSum t = slashedBalanceSum s := by
    unfold slashedBalanceSum
    rw [slashings]
  unfold sharedPotential at bound
  rw [pendingDepositSum_eq_of_pendingDeposits pending] at bound
  omega

/-- From Electra, the pending deposits do not raise the rest of the supply potential.

An applied deposit moves its amount from the queue to the shares, or less.

A postponed deposit stays in the queue. -/
theorem sharedPotential_processPendingDeposits {a b : BeaconState preset fork} {epoch : Nat}
    {electra : .pectra ≤ fork} (matched : BalancesMatch a)
    (computed : processPendingDeposits config checks a electra = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  -- Deposits applied in order raise the shares by at most their amounts.
  have raised := foldlM_ok_weighted
    (fun (s : BeaconState preset fork) c =>
      BalancesMatch s ∧ shareSum s epoch ≤ shareSum a epoch + c)
    (·.amount.toNat)
    (fun _ _ _ _ ⟨holds, bound⟩ step => ⟨(applyPendingDeposit_kept step).1 holds,
      by have := shareSum_applyPendingDeposit (epoch := epoch) holds step; omega⟩)
    (c := 0) ⟨matched, by omega⟩ run.applies
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  have shares : shareSum run.result epoch = shareSum run.next epoch := rfl
  unfold sharedPotential
  rw [shares]
  unfold pendingDepositSum
  simp only [electra, ↓reduceDIte]
  change pendingAmount run.pending.data.toList + _ ≤ _
  rw [run.split, run.pushed]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts raised ⊢
  omega

/-- A share stays its balance for a validator with an exit that can withdraw by the epoch. -/
theorem potentialShare_of_withdrawable {validator : Validator}
    (unslashed : validator.slashed = false)
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH) {epoch : Nat}
    (withdrawable : validator.withdrawableEpoch.toNat ≤ epoch) (balance : Nat) :
    potentialShare validator balance epoch = balance := by
  simp [potentialShare, unslashed, exiting, withdrawable]

/-- One consolidation moves an amount from a source whose share is its balance to a target.

So it does not raise the shares. -/
theorem shareSum_consolidate {s lowered raised : BeaconState preset fork}
    {consolidation : PendingConsolidation} {source : Validator} {balance : Gwei} {epoch : Nat}
    (found : getValidator s consolidation.sourceIndex = .ok source)
    (unslashed : source.slashed = false) (exiting : source.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (withdrawable : source.withdrawableEpoch.toNat ≤ epoch)
    (held : getBalance s consolidation.sourceIndex = .ok balance)
    (loweredOk : decreaseBalance s consolidation.sourceIndex
      (min balance source.effectiveBalance) = .ok lowered)
    (raisedOk : increaseBalance lowered consolidation.targetIndex
      (min balance source.effectiveBalance) = .ok raised) :
    shareSum raised epoch ≤ shareSum s epoch := by
  obtain ⟨inside, stored⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  have read : s.balances.data[consolidation.sourceIndex.toNat]? = some balance := by
    unfold getBalance at held
    split at held
    · rename_i read
      cases held
      exact read
    · cases held
  obtain ⟨insideBalance, rfl⟩ := decreaseBalance_eq_ok_iff.mp loweredOk
  have balanceEq : s.balances.data[consolidation.sourceIndex.toNat] = balance := by
    rw [Array.getElem?_eq_getElem insideBalance] at read
    exact Option.some.inj read
  have moved : (min balance source.effectiveBalance).toNat ≤ balance.toNat :=
    UInt64.le_iff_toNat_le.mp Std.min_le_left
  -- The source gives up the moved amount from a share that is its balance.
  have lowers := shares_le_of_one (a := s)
    (b := s.putBalance consolidation.sourceIndex.toNat insideBalance
      (Uint64.saturatingSub s.balances.data[consolidation.sourceIndex.toNat]
        (min balance source.effectiveBalance)))
    (epoch := epoch) (i := consolidation.sourceIndex.toNat)
    (c := (min balance source.effectiveBalance).toNat) (d := 0) rfl
    (fun j apart => by
      unfold potentialShareAt
      simp only [BeaconState.putBalance, Array.getElem?_set_ne insideBalance (Ne.symm apart)]
      exact Nat.le_refl _)
    (by
      unfold potentialShareAt
      simp only [BeaconState.putBalance, Array.getElem?_set_self insideBalance,
        Array.getElem?_eq_getElem inside, stored, Option.map_some, Option.getD_some, read,
        Nat.add_zero, potentialShare_of_withdrawable unslashed exiting withdrawable,
        Uint64.toNat_saturatingSub, balanceEq]
      omega)
    (.inl inside)
  -- The target takes at most the moved amount.
  obtain ⟨_, slashings, pending, bound⟩ := increaseBalance_potential raisedOk epoch
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at bound
  have same : slashedBalanceSum raised = slashedBalanceSum
      (s.putBalance consolidation.sourceIndex.toNat insideBalance
        (Uint64.saturatingSub s.balances.data[consolidation.sourceIndex.toNat]
          (min balance source.effectiveBalance))) := by
    unfold slashedBalanceSum
    rw [slashings]
  unfold sharedPotential at bound
  rw [pendingDepositSum_eq_of_pendingDeposits pending] at bound
  unfold shareSum at bound ⊢
  omega

/-- A consolidation debits an amount from a source whose share is its balance. -/
private theorem shareSum_debit {s lowered : BeaconState preset fork}
    {consolidation : PendingConsolidation} {source : Validator} {balance : Gwei} {epoch : Nat}
    (found : getValidator s consolidation.sourceIndex = .ok source)
    (unslashed : source.slashed = false) (exiting : source.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (withdrawable : source.withdrawableEpoch.toNat ≤ epoch)
    (held : getBalance s consolidation.sourceIndex = .ok balance)
    (loweredOk : decreaseBalance s consolidation.sourceIndex
      (min balance source.effectiveBalance) = .ok lowered) :
    shareSum lowered epoch + (min balance source.effectiveBalance).toNat ≤ shareSum s epoch := by
  obtain ⟨inside, stored⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  have read : s.balances.data[consolidation.sourceIndex.toNat]? = some balance := by
    unfold getBalance at held
    split at held
    · rename_i read
      cases held
      exact read
    · cases held
  obtain ⟨insideBalance, rfl⟩ := decreaseBalance_eq_ok_iff.mp loweredOk
  have balanceEq : s.balances.data[consolidation.sourceIndex.toNat] = balance := by
    rw [Array.getElem?_eq_getElem insideBalance] at read
    exact Option.some.inj read
  have moved : (min balance source.effectiveBalance).toNat ≤ balance.toNat :=
    UInt64.le_iff_toNat_le.mp Std.min_le_left
  have lowers := shares_le_of_one (a := s)
    (b := s.putBalance consolidation.sourceIndex.toNat insideBalance
      (Uint64.saturatingSub s.balances.data[consolidation.sourceIndex.toNat]
        (min balance source.effectiveBalance)))
    (epoch := epoch) (i := consolidation.sourceIndex.toNat)
    (c := (min balance source.effectiveBalance).toNat) (d := 0) rfl
    (fun j apart => by
      unfold potentialShareAt
      simp only [BeaconState.putBalance, Array.getElem?_set_ne insideBalance (Ne.symm apart)]
      exact Nat.le_refl _)
    (by
      unfold potentialShareAt
      simp only [BeaconState.putBalance, Array.getElem?_set_self insideBalance,
        Array.getElem?_eq_getElem inside, stored, Option.map_some, Option.getD_some, read,
        Nat.add_zero, potentialShare_of_withdrawable unslashed exiting withdrawable,
        Uint64.toNat_saturatingSub, balanceEq]
      omega)
    (.inl inside)
  unfold shareSum
  simpa using lowers

/-- A share rises by at most an amount added to the balance, when the effective balance also
rises by at most that amount. -/
private theorem potentialShare_raise_le (v : Validator) {effective : Gwei}
    (balance amount epoch : Nat)
    (le : effective.toNat ≤ v.effectiveBalance.toNat + amount) :
    potentialShare { v with effectiveBalance := effective } (balance + amount) epoch ≤
      potentialShare v balance epoch + amount := by
  unfold potentialShare
  simp only
  split
  · simp
  · split
    · omega
    · simp only [Nat.max_def]
      split <;> split <;> omega

/-- From PQ the credit of a consolidation and the frozen raise of its target raise the shares by
at most the moved amount. -/
private theorem shareSum_creditRaise {lowered raised frozen : BeaconState preset fork}
    {pq : .pq ≤ fork} {target : ValidatorIndex} {amount : Gwei} {epoch : Nat}
    (raisedOk : increaseBalance lowered target amount = .ok raised)
    (frozenOk : increaseFrozenEffectiveBalance raised pq target amount = .ok frozen) :
    shareSum frozen epoch ≤ shareSum lowered epoch + amount.toNat := by
  obtain ⟨insideBalance, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp raisedOk
  have credit : (lowered.balances.data[target.toNat] + amount).toNat =
      lowered.balances.data[target.toNat].toNat + amount.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  -- Only the target's share changes, by at most the amount.
  have otherBalance : ∀ j, j ≠ target.toNat →
      (lowered.putBalance target.toNat insideBalance
        (lowered.balances.data[target.toNat] + amount)).balances.data[j]? =
        lowered.balances.data[j]? := by
    intro j apart
    simp only [BeaconState.putBalance, Array.getElem?_set_ne insideBalance (Ne.symm apart)]
  have targetBalance : (lowered.putBalance target.toNat insideBalance
      (lowered.balances.data[target.toNat] + amount)).balances.data[target.toNat]? =
      some (lowered.balances.data[target.toNat] + amount) := by
    simp only [BeaconState.putBalance, Array.getElem?_set_self insideBalance]
  have stored : lowered.balances.data[target.toNat]? = some lowered.balances.data[target.toNat] :=
    Array.getElem?_eq_getElem insideBalance
  unfold increaseFrozenEffectiveBalance at frozenOk
  simp only [bind, Except.bind, pure, Except.pure] at frozenOk
  -- The credit alone, when the raise keeps the state.
  have creditOnly : shareSum (lowered.putBalance target.toNat insideBalance
      (lowered.balances.data[target.toNat] + amount)) epoch ≤
      shareSum lowered epoch + amount.toNat := by
    unfold shareSum
    refine shares_le_of_one (i := target.toNat) (c := 0) rfl (fun j apart => ?_) ?_ (.inr rfl)
    · unfold potentialShareAt
      simp only [BeaconState.putBalance] at otherBalance ⊢
      rw [otherBalance j apart]
    · unfold potentialShareAt
      simp only [BeaconState.putBalance] at targetBalance ⊢
      rw [targetBalance, stored]
      cases lowered.validators.data[target.toNat]? with
      | none => simp
      | some v =>
        simp only [Option.map_some, Option.getD_some, Nat.add_zero]
        have := potentialShare_le_add v (lowered.balances.data[target.toNat]).toNat
          (lowered.balances.data[target.toNat] + amount).toNat epoch
        omega
  split at frozenOk
  · cases frozenOk
  rename_i v found
  split at frozenOk
  · cases frozenOk
    exact creditOnly
  split at frozenOk
  · cases frozenOk
    exact creditOnly
  split at frozenOk
  · cases frozenOk
  rename_i sum summed
  rw [liftArith, mapError_ok_iff, EthLib.Base.Uint64.addChecked_ok_iff] at summed
  obtain ⟨insideValidator, rfl⟩ := setValidator_ok frozenOk
  have read := getValidator_eq_ok_iff.mp found
  simp only [BeaconState.putBalance] at read
  -- The raised effective balance is at most the old one plus the amount.
  have raisedLe : (min (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
      (withdrawalMaxEffectiveBalance preset fork v)).toNat ≤
        v.effectiveBalance.toNat + amount.toNat := by
    have small : (amount % preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ sum.toNat := by
      rw [UInt64.toNat_mod, summed.2]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_left _ _)
    have below := UInt64.le_iff_toNat_le.mp
      (Std.min_le_left (a := sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
        (b := withdrawalMaxEffectiveBalance preset fork v))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr small), summed.2] at below
    omega
  unfold shareSum
  refine shares_le_of_one (i := target.toNat) (c := 0) (by simp [BeaconState.putValidator,
    Serialization.Ssz.RootedForkList.data_set, BeaconState.putBalance]) (fun j apart => ?_) ?_
    (.inr rfl)
  · unfold potentialShareAt
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_ne insideValidator (Ne.symm apart)]
    simp only [BeaconState.putBalance] at otherBalance ⊢
    rw [otherBalance j apart]
  · unfold potentialShareAt
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self insideValidator, Option.map_some, Option.getD_some]
    simp only [BeaconState.putBalance] at targetBalance read ⊢
    rw [targetBalance, stored, read]
    simp only [Option.map_some, Option.getD_some, Nat.add_zero, credit]
    exact potentialShare_raise_le v _ _ epoch raisedLe

/-- One pass over the pending consolidations does not raise the shares.

Each source that moves a balance has an exit and can withdraw by the next epoch. -/
theorem shareSum_passPendingConsolidations {nextEpoch : Epoch} {epoch : Nat}
    (late : nextEpoch.toNat ≤ epoch) :
    ∀ {consolidations : List PendingConsolidation} {s : BeaconState preset fork} {result},
      (∀ c ∈ consolidations, ∃ validator,
        s.validators.data[c.sourceIndex.toNat]? = some validator ∧
          validator.exitEpoch ≠ FAR_FUTURE_EPOCH) →
      passPendingConsolidations nextEpoch s consolidations = .ok result →
      shareSum result.1 epoch ≤ shareSum s epoch
  | [], _, _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact Nat.le_refl _
  | consolidation :: rest, s, result, sources, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source found
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      have later := shareSum_passPendingConsolidations late
        (fun c member => sources c (List.mem_cons_of_mem _ member)) recur
      exact later
    split at computed
    · cases computed
      exact Nat.le_refl _
    split at computed
    · cases computed
    rename_i balance held
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    -- From PQ the frozen raise of the target follows the credit.
    obtain ⟨stepped, steppedOk, r, recur, rfl⟩ : ∃ stepped,
        (if pq : .pq ≤ fork then liftAccessor (increaseFrozenEffectiveBalance raised pq
          consolidation.targetIndex (min balance source.effectiveBalance)) else pure raised) =
          .ok stepped ∧ ∃ r, passPendingConsolidations nextEpoch stepped rest = .ok r ∧
          result = (r.1, r.2 + 1) := by
      split at computed
      · rename_i pq
        split at computed
        · cases computed
        rename_i stepped steppedOk
        split at computed
        · cases computed
        rename_i r recur
        cases computed
        exact ⟨stepped, by simp only [pq, ↓reduceDIte]; exact steppedOk, r, recur, rfl⟩
      · rename_i early
        split at computed
        · cases computed
        rename_i r recur
        cases computed
        exact ⟨raised, by simp only [early, ↓reduceDIte]; rfl, r, recur, rfl⟩
    -- The source is unslashed, has an exit and can withdraw by the next epoch.
    have read := liftAccessor_ok.mp found
    have unslashed : source.slashed = false := by simpa using ‹¬source.slashed = true›
    have withdrawable : source.withdrawableEpoch.toNat ≤ epoch := by
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹¬nextEpoch < source.withdrawableEpoch›)
      omega
    obtain ⟨validator, stored, exiting⟩ := sources consolidation List.mem_cons_self
    obtain ⟨inside, atIndex⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)
    have same : validator = source := by
      rw [Array.getElem?_eq_getElem inside, atIndex] at stored
      exact (Option.some.inj stored).symm
    have loweredEq := liftAccessor_ok.mp loweredOk
    have raisedEq := liftAccessor_ok.mp raisedOk
    have kept : raised.validators = s.validators :=
      (increaseBalance_validators raisedEq).trans (decreaseBalance_validators loweredEq)
    -- The frozen raise keeps every exit, and raises the shares by at most what the debit freed.
    have exits : ∀ c ∈ rest, ∃ validator,
        stepped.validators.data[c.sourceIndex.toNat]? = some validator ∧
          validator.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro c member
      obtain ⟨validator, found', exited⟩ := sources c (List.mem_cons_of_mem _ member)
      rw [← kept] at found'
      split at steppedOk
      · rcases increaseFrozenEffectiveBalance_cases (liftAccessor_ok.mp steppedOk) with
          rfl | ⟨v, effective, read', set⟩
        · exact ⟨validator, found', exited⟩
        · obtain ⟨inside', rfl⟩ := setValidator_ok set
          by_cases here : c.sourceIndex.toNat = consolidation.targetIndex.toNat
          · rw [here] at found' ⊢
            rw [read', Option.some.injEq] at found'
            subst found'
            refine ⟨{ v with effectiveBalance := effective }, ?_, exited⟩
            simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
          · refine ⟨validator, ?_, exited⟩
            simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
              Array.getElem?_set_ne inside' (Ne.symm here)] using found'
      · cases steppedOk
        exact ⟨validator, found', exited⟩
    have bound : shareSum stepped epoch ≤ shareSum s epoch := by
      split at steppedOk
      · have debit := shareSum_debit read unslashed (same ▸ exiting) withdrawable
          (liftAccessor_ok.mp held) loweredEq
        have credit := shareSum_creditRaise raisedEq (liftAccessor_ok.mp steppedOk)
          (epoch := epoch)
        omega
      · cases steppedOk
        exact shareSum_consolidate read unslashed (same ▸ exiting) withdrawable
          (liftAccessor_ok.mp held) loweredEq raisedEq
    have later := shareSum_passPendingConsolidations late exits recur
    exact later.trans bound

/-- From Electra, the pending consolidations do not raise the rest of the supply potential.

The epoch must be at least the next one, where the pass reads the withdrawable epochs. -/
theorem sharedPotential_processPendingConsolidations {a b : BeaconState preset fork}
    {epoch : Nat} {electra : .pectra ≤ fork}
    (consolidations : PendingConsolidationInvariant config a)
    (late : (getCurrentEpoch a).toNat + 1 ≤ epoch)
    (computed : processPendingConsolidations a electra = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass computed
  have pending := (processPendingConsolidations_effectiveSupply_eq computed).2
  -- The step keeps the registry that its pass leaves.
  have validators : b.validators = result.1.validators := by
    obtain ⟨other, passedOther, same⟩ : ∃ other, passPendingConsolidations
        (getCurrentEpoch a + 1) a (a.pendingConsolidations electra).data.toList = .ok other ∧
        b.validators = other.1.validators := by
      simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at computed
      split at computed
      · cases computed
      rename_i nextEpoch next
      split at computed
      · cases computed
      rename_i passedNext
      cases computed
      have added := liftAccessor_ok.mp next
      rw [liftArith, mapError_ok_iff, EthLib.Base.Uint64.addChecked_ok_iff] at added
      have eq := UInt64.toNat_inj.mp
        (added.2.trans (EthLib.Base.Uint64.toNat_add_of_lt added.1).symm)
      rw [eq] at passedNext
      exact ⟨_, passedNext, rfl⟩
    obtain rfl := Except.ok.inj (passed.symm.trans passedOther)
    exact same
  -- The next epoch that the pass reads wraps at most down.
  have next : (getCurrentEpoch a + 1).toNat ≤ epoch := by
    rw [UInt64.toNat_add]
    exact (Nat.mod_le _ _).trans late
  -- Each source has an exit in the registry.
  have shares := shareSum_passPendingConsolidations next (fun consolidation member =>
    let ⟨validator, found, _, _, exited⟩ := (consolidations electra).2 consolidation member
    ⟨validator, found, exited⟩) passed
  have same : shareSum b epoch = shareSum result.1 epoch := by
    unfold shareSum potentialShareAt
    rw [balances, validators]
  unfold sharedPotential
  rw [pending, same]
  omega

/-! ## The epoch -/

/-- The facts that the steps of an epoch keep.

The invariant of the pending consolidations holds, and each validator has a balance.

The epoch stays the one before the steps. -/
structure EpochShape (config : Config) (current : Epoch) (s : BeaconState preset fork) :
    Prop where
  /-- The invariant of the pending consolidations holds. -/
  consolidations : PendingConsolidationInvariant config s
  /-- Each validator has a balance. -/
  matched : BalancesMatch s
  /-- The state is at the epoch. -/
  epoch : getCurrentEpoch s = current

/-- A stage other than justification keeps the facts.

Every stage keeps the invariant of the pending consolidations and the slot. -/
theorem EpochShape.of_edge {current : Epoch} {stage : EpochStage} {a b : BeaconState preset fork}
    (edge : Edge config checks stage a b) (other : stage ≠ .justification)
    (shape : EpochShape config current a) : EpochShape config current b := by
  refine ⟨edge.pendingConsolidationInvariant shape.consolidations,
    edge.balancesMatch_of_not_justification other shape.matched, ?_⟩
  rw [← shape.epoch]
  simp only [getCurrentEpoch, edge.slot_eq]

/-- Justification, the update of the scores and the rewards keep the facts. -/
theorem EpochShape.head {current : Epoch} {a b : BeaconState preset fork}
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards] a b)
    (shape : EpochShape config current a) : EpochShape config current b := by
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  cases trace
  rename_i justified scored
  -- Justification changes only the checkpoints and their bits.
  have kept : EpochShape config current justified := by
    rw [processJustificationAndFinalization_eq (action_cases.mp justifiedOk)]
    exact ⟨shape.consolidations, shape.matched, shape.epoch⟩
  exact (kept.of_edge (action_cases.mp scoredOk) nofun).of_edge (action_cases.mp rewardedOk) nofun

/-- From PQ, the reserve rewards raise the rest of the supply potential by at most the rise of the
balances.

Each credit raises one balance, and a share rises by at most the rise of its balance.

Before PQ the stage keeps the state. -/
theorem sharedPotential_reserveRewards {a b : BeaconState preset fork} {epoch : Nat}
    (edge : Edge config checks .reserveRewards a b) :
    sharedPotential b epoch + balanceSum a ≤ sharedPotential a epoch + balanceSum b := by
  simp only [Edge] at edge
  split at edge
  · refine processReserveRewards_rel
      (fun s t => sharedPotential t epoch + balanceSum s ≤ sharedPotential s epoch + balanceSum t)
      (fun _ => Nat.le_refl _) (fun one two => by omega) (fun {s t _ _} raised => ?_) edge
    obtain ⟨_, slashings, -, bound⟩ := increaseBalance_potential raised epoch
    have credited := balanceSum_increaseBalance raised
    rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at bound
    -- A credit keeps the slashed balances.
    have same : slashedBalanceSum t = slashedBalanceSum s := by
      unfold slashedBalanceSum
      rw [slashings]
    omega
  · subst edge
    exact Nat.le_refl _

/-- From PQ, a step of the seat pass does not raise the supply potential.

It keeps the slashings and the queue of pending deposits. -/
private def SeatLow (epoch : Nat) (s t : BeaconState preset fork) : Prop :=
  supplyPotential t epoch ≤ supplyPotential s epoch ∧ t.slashings = s.slashings ∧
    t.pendingDeposits = s.pendingDeposits

/-- A seat booking writes the churn, the records and at most an activation epoch. -/
private theorem seatLow_moveToAttestingSet {epoch : Nat} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {amount : Gwei} {booked : Epoch}
    (moved : moveToAttestingSet config s pq index amount = .ok (t, booked)) :
    SeatLow epoch s t := by
  unfold moveToAttestingSet at moved
  obtain ⟨⟨churned, _⟩, churnOk, rest⟩ := bind_ok_iff.mp moved
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnOk
  simp only [ConsolidationChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
  split at rest
  · obtain ⟨u, set, done⟩ := bind_ok_iff.mp rest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    rw [setValidator_eq_setValidatorAt] at set
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    have stored := getValidator_eq_ok_iff.mp found
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at stored
    refine ⟨supplyPotential_putValidator _ inside _ epoch fun balance => ?_, rfl, rfl⟩
    rw [stored]
    exact Nat.le_of_eq (potentialShare_congr rfl rfl rfl rfl balance epoch)
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨Nat.le_refl _, rfl, rfl⟩

/-- From PQ, the seat pass does not raise the rest of the supply potential.

Its bookings write records and activation epochs, and its exits start from no exit. -/
private theorem sharedPotential_seatPass {epoch : Nat} {s pruned seated t : BeaconState preset fork}
    {pq : .pq ≤ fork} (prunedOk : pruneAttesterRecords s pq = .ok pruned)
    (seatedOk : processSeatUpdates config pruned pq = .ok seated)
    (exitedOk : exitUnseatedEntrants config seated pq = .ok t) :
    sharedPotential t epoch ≤ sharedPotential s epoch := by
  have refl : ∀ a : BeaconState preset fork, SeatLow epoch a a :=
    fun _ => ⟨Nat.le_refl _, rfl, rfl⟩
  have trans : ∀ {a m b : BeaconState preset fork}, SeatLow epoch a m → SeatLow epoch m b →
      SeatLow epoch a b :=
    fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩
  have pruning : SeatLow epoch s pruned := by
    obtain ⟨_, rfl⟩ := pruneAttesterRecords_eq prunedOk
    exact refl _
  have seating : SeatLow epoch pruned seated :=
    processSeatUpdates_of (SeatLow epoch) refl trans
      (fun moved => seatLow_moveToAttestingSet moved)
      (fun replace => by
        rw [replaceAttestingValidator_eq] at replace
        obtain ⟨⟨moved, _⟩, moveOk, replace⟩ := bind_ok_iff.mp replace
        have first := seatLow_moveToAttestingSet (epoch := epoch) moveOk
        dsimp only at replace
        repeat' split at replace
        all_goals first
          | (cases replace; done)
          | (simp only [pure, Except.pure, Except.ok.injEq] at replace
             subst replace
             exact first))
      seatedOk
  -- An unseated entrant starts to exit from no exit, which lowers its share.
  have exiting : SeatLow epoch seated t :=
    exitUnseatedEntrants_of (SeatLow epoch) refl trans
      (fun found far _ _ set => by
        obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
        have stored := getValidatorAt_eq_ok_iff.mp found
        rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at stored
        refine ⟨supplyPotential_putValidator _ inside _ epoch fun balance => ?_, rfl, rfl⟩
        rw [stored]
        apply potentialShare_le_of_far far <;> rfl) exitedOk
  obtain ⟨bound, slashings, -⟩ := trans pruning (trans seating exiting)
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared,
    slashedBalanceSum_eq_of_slashings slashings] at bound
  omega

/-- A stage after the reserve rewards does not raise the rest of the supply potential.

The epoch must be at least the next one. -/
theorem sharedPotential_edge {current : Epoch} {epoch : Nat} {stage : EpochStage}
    {a b : BeaconState preset fork} (member : stage ∈ stagesAfter .reserveRewards)
    (shape : EpochShape config current a) (late : current.toNat + 1 ≤ epoch)
    (edge : Edge config checks stage a b) : sharedPotential b epoch ≤ sharedPotential a epoch := by
  cases stage
  case justification | inactivity | rewards | reserveRewards => exact absurd member (by decide)
  case registry => exact sharedPotential_processRegistryUpdates edge
  case slashings => exact sharedPotential_processSlashings edge
  case pendingDeposits =>
    simp only [Edge] at edge
    split at edge
    · -- At every fork the pass applies the one `applyPendingDeposit`.
      unfold processPendingDepositsAtFork at edge
      exact sharedPotential_processPendingDeposits shape.matched edge
    · subst edge
      exact Nat.le_refl _
  case pendingConsolidations =>
    simp only [Edge] at edge
    split at edge
    · exact sharedPotential_processPendingConsolidations shape.consolidations
        (by rw [shape.epoch]; exact late) edge
    · subst edge
      exact Nat.le_refl _
  case effectiveBalances => exact sharedPotential_processEffectiveBalanceUpdates edge
  case seats =>
    simp only [Edge] at edge
    split at edge
    · obtain ⟨_, _, prunedOk, seatedOk, exitedOk⟩ := edge
      exact sharedPotential_seatPass prunedOk seatedOk exitedOk
    · subst edge
      exact Nat.le_refl _
  -- The other stages keep the registry, the balances and the queue.
  case payments =>
    have records := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    have pending : b.pendingDeposits = a.pendingDeposits := by
      simp only [Edge] at edge
      split at edge
      · rw [processBuilderPendingPayments_eq edge]
      · rw [edge]
    exact Nat.le_of_eq (readsSupply_shared epoch records.1 records.2.1 pending)
  case participation =>
    have records := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    have pending : b.pendingDeposits = a.pendingDeposits := by
      simp only [Edge] at edge
      split at edge
      · subst edge
        rfl
      · cases edge
        rfl
    exact Nat.le_of_eq (readsSupply_shared epoch records.1 records.2.1 pending)
  all_goals
    have records := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    have load := loadKeptLaws.epochEdge (by exact ⟨nofun, nofun, nofun, nofun⟩)
      (action_cases.mpr edge)
    exact Nat.le_of_eq (readsSupply_shared epoch records.1 records.2.1 load.2)

/-- The stages after the reserve rewards do not raise the rest of the supply potential.

The epoch must be at least the next one. -/
theorem sharedPotential_tail {current : Epoch} {epoch : Nat} {a b : BeaconState preset fork}
    (shape : EpochShape config current a) (late : current.toNat + 1 ≤ epoch)
    (trace : EpochTrace (action config checks) (stagesAfter .reserveRewards) a b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  have carried := trace.transport (fun s t => EpochShape config current s →
      EpochShape config current t ∧ sharedPotential t epoch ≤ sharedPotential s epoch)
    (fun _ shape => ⟨shape, Nat.le_refl _⟩)
    (fun one two shape => by
      obtain ⟨middle, first⟩ := one shape
      obtain ⟨last, second⟩ := two middle
      exact ⟨last, second.trans first⟩)
    (fun stage member _ _ ok shape => by
      have edge := action_cases.mp ok
      refine ⟨shape.of_edge edge ?_, sharedPotential_edge member shape late edge⟩
      rintro rfl
      exact absurd member (by decide))
  exact (carried shape).2

/-- The potential without the slashed balances is at most the supply plus the effective balances.

Each validator has a balance. -/
theorem sharedPotential_le_supply (state : BeaconState preset fork) (epoch : Nat)
    (matched : BalancesMatch state) :
    sharedPotential state epoch ≤
      balanceSum state + pendingDepositSum state + effectiveBalanceSum state := by
  -- The balances, read at each position of the registry, sum to the balances.
  have balances : balanceSum state = ((List.range state.validators.data.size).map fun j =>
      ((state.balances.data[j]?).map (·.toNat)).getD 0).sum := by
    unfold balanceSum
    rw [← matched]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i first second
      simp [Array.getElem?_eq_getElem (by simpa using first)]
  -- Each share is at most the balance plus the effective balance.
  have shares : shareSum state epoch ≤ ((List.range state.validators.data.size).map fun j =>
      ((state.balances.data[j]?).map (·.toNat)).getD 0 +
        ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0).sum := by
    refine sum_map_le_sum_map fun j _ => ?_
    unfold potentialShareAt
    cases state.validators.data[j]? with
    | none => exact Nat.zero_le _
    | some validator =>
      simp only [Option.map_some, Option.getD_some]
      unfold potentialShare
      split
      · exact Nat.zero_le _
      · split <;> omega
  rw [List.sum_map_add, ← balances, ← effectiveBalanceSum_eq_sum_range] at shares
  unfold sharedPotential
  omega

end EthLib.Consensus
