module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.Shape
public import EthLib.Consensus.Proofs.Transition.RegisteredValidators
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts

/-!
# Proofs: an upgrade raises the supply potential only by the excess of slashed balances

Most upgrades carry the registry, the balances and the slashings as they are.

The upgrade to Electra moves the balance of each validator not yet active to a pending deposit.

It also queues the excess of each compounding balance above the least balance to activate.

Before Electra each effective balance is at most that least balance, so no share grows.

A slashed validator has no share, so what the upgrade queues for it is new to the potential, once.

The upgrade to Gloas can only remove pending deposits, when it funds builders from them.

The upgrade to PQ first merges consolidation entries, which moves balances between shares.

When each source is unslashed, no share grows by more than another falls.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The balance that the upgrade to Electra would queue for one validator, if it is slashed.

That is its whole balance if it was never activated.

Otherwise it is the excess above the least balance to activate, with compounding credentials.

A slashed validator has no share to give that balance up from. -/
def slashedQueued (preset : Preset) (validator : Validator) (balance : Nat) : Nat :=
  if validator.slashed then
    if validator.activationEpoch = FAR_FUTURE_EPOCH then balance
    else if hasCompoundingWithdrawalCredential validator then
      balance - preset.MIN_ACTIVATION_BALANCE.toNat
    else 0
  else 0

/-- The balance that the upgrade to Electra would queue for the slashed validators.

It counts the whole balance of a slashed validator never activated.

It counts the compounding excess of the other slashed validators. -/
def slashedExcess {fork : Fork} (state : BeaconState preset fork) : Nat :=
  ((List.range state.validators.data.size).map fun j =>
    ((state.validators.data[j]?).map fun validator =>
      slashedQueued preset validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0)).getD
        0).sum

/-- What one validator adds to the potential and to the balance that Electra would queue for it. -/
private def upgradeTerm (preset : Preset) (validator : Validator) (balance epoch : Nat) : Nat :=
  potentialShare validator balance epoch + slashedQueued preset validator balance

/-- The term of the validator at a position, and zero past the registry. -/
private def upgradeTermAt {fork : Fork} (state : BeaconState preset fork) (epoch j : Nat) : Nat :=
  ((state.validators.data[j]?).map fun validator =>
    upgradeTerm preset validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD 0

/-- The sum of the terms over the registry. -/
private def upgradeTerms {fork : Fork} (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((List.range state.validators.data.size).map (upgradeTermAt state epoch)).sum

/-- The potential plus the queued slashed balances splits into the queues and the terms. -/
private theorem supplyPotential_add_slashedExcess {fork : Fork} (state : BeaconState preset fork)
    (epoch : Nat) :
    supplyPotential state epoch + slashedExcess state =
      slashedBalanceSum state + pendingDepositSum state + upgradeTerms state epoch := by
  unfold supplyPotential slashedExcess upgradeTerms
  rw [Nat.add_assoc (slashedBalanceSum state + pendingDepositSum state), ← List.sum_map_add]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  unfold upgradeTermAt upgradeTerm
  cases state.validators.data[j]? <;> rfl

/-- The same registry, balances and slashings, with no more queued, give no more potential. -/
private theorem supplyPotential_le_of_kept {fork post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (validators : after.validators.data = state.validators.data)
    (balances : after.balances.data = state.balances.data)
    (slashings : after.slashings = state.slashings)
    (pending : pendingDepositSum after ≤ pendingDepositSum state) (epoch : Nat) :
    supplyPotential after epoch ≤ supplyPotential state epoch := by
  unfold supplyPotential
  rw [validators, balances, slashedBalanceSum_eq_of_slashings slashings]
  omega

/-- A share does not grow when the slashed flag and the effective balance stay.

The exit and withdrawable epochs must not rise. -/
private theorem potentialShare_le_of_lower {v w : Validator} (slashed : w.slashed = v.slashed)
    (effective : w.effectiveBalance = v.effectiveBalance)
    (withdrawable : w.withdrawableEpoch.toNat ≤ v.withdrawableEpoch.toNat)
    (exit : w.exitEpoch.toNat ≤ v.exitEpoch.toNat) (balance epoch : Nat) :
    potentialShare w balance epoch ≤ potentialShare v balance epoch := by
  -- An exit below a set exit is set, since the far future epoch is the largest.
  have set : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro unset same
    apply unset
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have top := v.exitEpoch.toNat_lt
    rw [same] at exit
    exact UInt64.toNat_inj.mp (by omega)
  unfold potentialShare
  rw [slashed, effective]
  by_cases zero : v.slashed = true
  · simp [zero]
  simp only [zero, Bool.false_eq_true, ↓reduceIte]
  by_cases old : v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch.toNat ≤ epoch
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨set old.1, Nat.le_trans withdrawable old.2⟩),
      ite_eq_left_of_eq_true _ _ (eq_true old)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false old)]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _

/-- A state with the same registry and balances queues the same slashed balances. -/
private theorem slashedExcess_eq_of_kept {fork post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (validators : after.validators.data = state.validators.data)
    (balances : after.balances.data = state.balances.data) :
    slashedExcess after = slashedExcess state := by
  unfold slashedExcess
  rw [validators, balances]

/-- A sum over a range falls by an amount when one term does and the others stay. -/
private theorem sum_range_add_le {f g : Nat → Nat} {index amount : Nat} :
    ∀ {n : Nat}, index < n → (∀ j, j ≠ index → f j = g j) → f index + amount ≤ g index →
      ((List.range n).map f).sum + amount ≤ ((List.range n).map g).sum
  | 0, inside, _, _ => absurd inside (Nat.not_lt_zero _)
  | n + 1, inside, others, moved => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases last : index = n
    · subst last
      have same : ((List.range index).map f).sum = ((List.range index).map g).sum :=
        congrArg List.sum (List.map_congr_left fun j member =>
          others j (Nat.ne_of_lt (List.mem_range.mp member)))
      omega
    · have earlier := sum_range_add_le (n := n) (by omega) others moved
      have kept := others n (Ne.symm last)
      omega

/-- The terms fall by an amount when the term at one position does and the others stay. -/
private theorem upgradeTerms_add_le {fork : Fork} {state after : BeaconState preset fork}
    {index epoch amount : Nat} (size : after.validators.data.size = state.validators.data.size)
    (inside : index < state.validators.data.size)
    (others : ∀ j, j ≠ index → after.validators.data[j]? = state.validators.data[j]? ∧
      after.balances.data[j]? = state.balances.data[j]?)
    (moved : upgradeTermAt after epoch index + amount ≤ upgradeTermAt state epoch index) :
    upgradeTerms after epoch + amount ≤ upgradeTerms state epoch := by
  unfold upgradeTerms
  rw [size]
  refine sum_range_add_le inside (fun j other => ?_) moved
  unfold upgradeTermAt
  rw [(others j other).1, (others j other).2]

/-- Queueing a validator not yet active gives up at least its balance from its term. -/
private theorem upgradeTerm_preActivation (validator : Validator) (balance epoch : Nat)
    (waiting : validator.activationEpoch = FAR_FUTURE_EPOCH) :
    upgradeTerm preset
        { validator with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH }
        0 epoch + balance ≤
      upgradeTerm preset validator balance epoch := by
  unfold upgradeTerm potentialShare slashedQueued
  by_cases slashed : validator.slashed = true
  · simp [slashed, waiting]
  · simp only [slashed]
    split_ifs <;> simp

/-- Queueing the excess of a compounding balance gives up at least that excess from its term.

The effective balance must be at most the least balance to activate. -/
private theorem upgradeTerm_compounding (validator : Validator) (balance epoch : Nat)
    (compounding : hasCompoundingWithdrawalCredential validator = true)
    (capped : validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat)
    (above : preset.MIN_ACTIVATION_BALANCE.toNat < balance) :
    upgradeTerm preset validator preset.MIN_ACTIVATION_BALANCE.toNat epoch +
        (balance - preset.MIN_ACTIVATION_BALANCE.toNat) ≤
      upgradeTerm preset validator balance epoch := by
  unfold upgradeTerm potentialShare slashedQueued
  by_cases slashed : validator.slashed = true
  · simp only [slashed, compounding]
    split_ifs <;> omega
  · simp only [slashed]
    split_ifs <;> omega

/-- Queueing a validator not yet active never raises the potential plus the slashed queue.

It keeps each activation epoch, and only zeroes an effective balance. -/
private theorem queuePreActivation_step {state after : BeaconState preset .pectra}
    {index : ValidatorIndex} (computed : queuePreActivation state (by decide) index = .ok after)
    (epoch : Nat)
    (waiting : ∀ validator, state.validators.data[index.toNat]? = some validator →
      validator.activationEpoch = FAR_FUTURE_EPOCH) :
    supplyPotential after epoch + slashedExcess after ≤
        supplyPotential state epoch + slashedExcess state ∧
      (∀ j : Nat, (after.validators.data[j]?).map Validator.activationEpoch =
        (state.validators.data[j]?).map Validator.activationEpoch) ∧
      ∀ validator ∈ after.validators.data,
        validator ∈ state.validators.data ∨ validator.effectiveBalance = 0 := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, balance, gotBalance, pending, appended, _, set₁, _, set₂, shape⟩ :=
    computed
  obtain ⟨inside₁, rfl⟩ := setBalance_ok set₁
  obtain ⟨inside₂, rfl⟩ := setValidator_ok set₂
  have read := getValidator_eq_ok_iff.mp found
  have readBalance := getBalance_eq_ok_iff.mp gotBalance
  have inside : index.toNat < state.validators.data.size := inside₂
  -- The validator at the index has a zero effective balance, and its balance becomes zero.
  have validators : after.validators.data = state.validators.data.set index.toNat
      { validator with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH }
      inside := by
    rw [← shape]
    simp [BeaconState.putValidator, BeaconState.putBalance]
  have balances : after.balances.data = state.balances.data.set index.toNat 0 inside₁ := by
    rw [← shape]
    simp [BeaconState.putValidator, BeaconState.putBalance]
  have slashings : after.slashings = state.slashings := by
    rw [← shape]
    rfl
  -- Its balance waits as a pending deposit.
  have pendingSum : pendingDepositSum after = pendingDepositSum state + balance.toNat := by
    have queued : after.pendingDeposits (by decide) = pending := by
      rw [← shape]
    rw [pendingDepositSum_of_electra (by decide), pendingDepositSum_of_electra (by decide), queued]
    simp only [appendWithinLimit_data appended, Array.toList_push, pendingAmount, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  clear shape set₁ set₂ inside₂
  refine ⟨?_, fun j => ?_, fun member mem => ?_⟩
  · rw [supplyPotential_add_slashedExcess, supplyPotential_add_slashedExcess,
      slashedBalanceSum_eq_of_slashings slashings, pendingSum]
    have terms := upgradeTerms_add_le (after := after) (state := state) (epoch := epoch)
      (amount := balance.toNat) (by rw [validators, Array.size_set]) inside
      (fun j other => by
        rw [validators, balances]
        simp only [Array.getElem?_set, Ne.symm other, ite_false]
        exact ⟨trivial, trivial⟩)
      (by
        unfold upgradeTermAt
        rw [validators, balances]
        simp only [Array.getElem?_set, ite_true, read, readBalance]
        simpa using upgradeTerm_preActivation (preset := preset) validator balance.toNat epoch
          (waiting validator read))
    omega
  · rw [validators, Array.getElem?_set]
    split
    · rename_i same
      subst same
      rw [read]
      rfl
    · rfl
  · rw [validators] at mem
    rcases Array.mem_or_eq_of_mem_set mem with old | rfl
    · exact .inl old
    · exact .inr rfl

/-- Queueing a compounding excess never raises the potential plus the slashed queue.

Each effective balance must be at most the least balance to activate.

It keeps the registry. -/
private theorem queueCompoundingExcess_step {state after : BeaconState preset .pectra}
    {index : Nat} (computed : queueCompoundingExcess state (by decide) index = .ok after)
    (epoch : Nat)
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) :
    supplyPotential after epoch + slashedExcess after ≤
        supplyPotential state epoch + slashedExcess state ∧
      after.validators = state.validators := by
  unfold queueCompoundingExcess at computed
  split at computed
  · rename_i validator read
    split at computed
    · rename_i compounding
      obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps (liftAccessor_ok.mp computed)
      have inside := (Array.getElem?_eq_some_iff.mp read).1
      -- The registry is within its limit, so the index names the position.
      have small : index.toUInt64.toNat = index :=
        toNat_toUInt64_of_lt (BeaconState.registryWithinLimit_of_lt (by decide) state) inside
      by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
      · obtain ⟨insideBalance, lowered⟩ := setBalance_ok (run.loweredOk above)
        have readBalance := getBalance_eq_ok_iff.mp run.balanceOk
        have result : run.result = { state.putBalance _ insideBalance preset.MIN_ACTIVATION_BALANCE
            with pendingDeposits := fun _ => run.pending } := by
          simp only [QueueExcessActiveBalanceRun.result, above, ↓reduceIte, lowered]
        rw [result]
        refine ⟨?_, rfl⟩
        have below := UInt64.lt_iff_toNat_lt.mp above
        -- The excess above the least balance to activate waits as a pending deposit.
        have pendingSum : pendingDepositSum { state.putBalance _ insideBalance
              preset.MIN_ACTIVATION_BALANCE with pendingDeposits := fun _ => run.pending } =
            pendingDepositSum state +
              (run.balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
          rw [pendingDepositSum_of_electra (by decide), pendingDepositSum_of_electra (by decide)]
          simp only [appendWithinLimit_data (run.pendingOk above), Array.toList_push,
            pendingAmount, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero]
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
        rw [supplyPotential_add_slashedExcess, supplyPotential_add_slashedExcess, pendingSum]
        have terms := upgradeTerms_add_le (state := state) (epoch := epoch) (index := index)
          (after := { state.putBalance _ insideBalance preset.MIN_ACTIVATION_BALANCE
            with pendingDeposits := fun _ => run.pending })
          (amount := run.balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) rfl inside
          (fun j other => by
            refine ⟨rfl, ?_⟩
            simp only [BeaconState.putBalance, Array.getElem?_set, small]
            rw [ite_eq_right (Ne.symm other)])
          (by
            unfold upgradeTermAt
            simp only [BeaconState.putBalance, Array.getElem?_set, small, ite_true, read]
            rw [small] at readBalance insideBalance
            simp only [readBalance, Option.map_some, Option.getD_some]
            exact upgradeTerm_compounding validator _ epoch compounding
              (capped validator (Array.mem_of_getElem? read)) below)
        have : slashedBalanceSum { state.putBalance _ insideBalance
            preset.MIN_ACTIVATION_BALANCE with pendingDeposits := fun _ => run.pending } =
            slashedBalanceSum state := rfl
        omega
      · have result : run.result = state := by
          simp only [QueueExcessActiveBalanceRun.result, above, ↓reduceIte]
        rw [result]
        exact ⟨le_rfl, rfl⟩
    · cases computed
      exact ⟨le_rfl, rfl⟩
  · cases computed
    exact ⟨le_rfl, rfl⟩

/-- Queueing the validators not yet active never raises the potential plus the slashed queue.

It keeps each effective balance at most the least balance to activate. -/
private theorem queuePreActivations_le {start middle : BeaconState preset .pectra} (epoch : Nat)
    (computed : (preActivationIndices start).foldlM
      (fun state index => queuePreActivation state (by decide) index) start = .ok middle)
    (capped : ∀ validator ∈ start.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) :
    supplyPotential middle epoch + slashedExcess middle ≤
        supplyPotential start epoch + slashedExcess start ∧
      ∀ validator ∈ middle.validators.data,
        validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat := by
  refine (foldlM_ok_invariant_of_mem (xs := preActivationIndices start)
    (P := fun state : BeaconState preset .pectra =>
      supplyPotential state epoch + slashedExcess state ≤
          supplyPotential start epoch + slashedExcess start ∧
        (∀ validator ∈ state.validators.data,
          validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) ∧
        ∀ j : Nat, (state.validators.data[j]?).map Validator.activationEpoch =
          (start.validators.data[j]?).map Validator.activationEpoch)
    ?_ ⟨le_rfl, capped, fun _ => rfl⟩ computed).imp_right And.left
  intro state index after member ⟨bound, least, epochs⟩ step
  -- The validator at the index is still not active.
  obtain ⟨waiting, found, far⟩ := preActivation_waiting
    (BeaconState.RegistryWithinLimit.indexable (start.validators.bound (by decide))) member
  have still : ∀ validator, state.validators.data[index.toNat]? = some validator →
      validator.activationEpoch = FAR_FUTURE_EPOCH := by
    intro validator read
    have same := epochs index.toNat
    rw [read, found] at same
    simp only [Option.map_some, Option.some.injEq] at same
    rw [same, far]
  obtain ⟨fell, kept, zeroed⟩ := queuePreActivation_step step epoch still
  refine ⟨fell.trans bound, fun validator member => ?_, fun j => (kept j).trans (epochs j)⟩
  rcases zeroed validator member with old | zero
  · exact least validator old
  · rw [zero]
    exact Nat.zero_le _

/-- Queueing the compounding excesses never raises the potential plus the slashed queue.

Each effective balance must be at most the least balance to activate. -/
private theorem queueCompoundingExcesses_le {start after : BeaconState preset .pectra}
    {indices : List Nat} (epoch : Nat)
    (computed : indices.foldlM
      (fun state index => queueCompoundingExcess state (by decide) index) start = .ok after)
    (capped : ∀ validator ∈ start.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) :
    supplyPotential after epoch + slashedExcess after ≤
      supplyPotential start epoch + slashedExcess start :=
  (foldlM_ok_invariant
    (fun state : BeaconState preset .pectra =>
      supplyPotential state epoch + slashedExcess state ≤
          supplyPotential start epoch + slashedExcess start ∧
        ∀ validator ∈ state.validators.data,
          validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat)
    (fun _ _ _ ⟨bound, least⟩ step => by
      obtain ⟨fell, kept⟩ := queueCompoundingExcess_step step epoch least
      exact ⟨fell.trans bound, by rw [kept]; exact least⟩)
    ⟨le_rfl, capped⟩ computed).1

/-- The upgrade to Electra raises the supply potential by at most what it queues when slashed.

The caps of the preset are assumed in order, and each effective balance within its cap. -/
private theorem upgradeToElectra_supplyPotential_le {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (caps : CapOrder preset)
    (capped : EffectiveBalancesCapped pre) (computed : upgradeToElectra config pre = .ok after)
    (epoch : Nat) :
    supplyPotential after epoch ≤ supplyPotential pre epoch + slashedExcess pre := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  -- Before Electra each effective balance is at most the least balance to activate.
  have least : ∀ validator ∈ pre.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat := by
    intro validator member
    have cap := UInt64.le_iff_toNat_le.mp (capped validator member)
    have order := UInt64.le_iff_toNat_le.mp caps.activation
    -- Before PQ the bound is the cap, and before Electra the cap is the least balance.
    rw [capBoundAt_of_lt_pq (show Fork.dencun < .pq by decide)] at cap
    simp only [withdrawalMaxEffectiveBalance, show ¬Fork.pq ≤ Fork.dencun by decide,
      decide_false, Bool.false_and, Bool.false_eq_true,
      show ¬Fork.pectra ≤ Fork.dencun by decide, ↓reduceIte] at cap
    omega
  have first := queuePreActivations_le epoch queued least
  have second := queueCompoundingExcesses_le epoch compounded first.2
  -- The fields carry over, with no pending deposit yet.
  refine (Nat.le_add_right _ _).trans (second.trans (first.1.trans (Nat.add_le_add
    (supplyPotential_le_of_kept rfl rfl rfl ?_ epoch) (slashedExcess_eq_of_kept rfl rfl).le)))
  exact Nat.le_of_eq rfl

/-! ## The upgrade to PQ -/

/-- Every validator that a consolidation entry of a Heze state names is unslashed.

The merge at the upgrade to PQ moves the balance of such a source to its target.

It does so with no slashed check.

The share of a slashed source is zero, so its balance would enter the share of its target.

A registration that holds a key moves nothing, and a target may be slashed.

A state outside Heze satisfies it with nothing to check. -/
def RegisteredUnslashed (forked : ForkedBeaconState preset) : Prop :=
  ∀ pre : BeaconState preset .hegota, forked = ⟨.hegota, pre⟩ →
    ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, isConsolidationEntry r = true →
      ∀ v, pre.validators.data[r.validatorIndex.toNat]? = some v → v.slashed = false

/-- A registered validator with no exit is unslashed, since each slashed validator has an exit. -/
theorem RegisteredUnslashed.of_eligible {forked : ForkedBeaconState preset}
    (registrations : ∀ (heze : .hegota ≤ forked.fork) (before : forked.fork < .pq),
      RegisteredValidatorsEligible forked.state ⟨heze, before⟩)
    (exiting : SlashedExitAssigned forked.state) : RegisteredUnslashed forked := by
  intro pre same r member _ v found
  subst same
  obtain ⟨w, read, far, -⟩ := (registrations (show Fork.hegota ≤ .hegota by decide)
    (show Fork.hegota < .pq by decide)).eligible r member
  obtain rfl := Option.some.inj (read.symm.trans found)
  cases flag : w.slashed
  · rfl
  · exact absurd far (exiting _ w read flag)

/-- On a run, the consolidation entries of a Heze state after a slot name unslashed sources. -/
theorem RegisteredUnslashed.of_run {g : ForkedBeaconState preset}
    {pre next : BeaconState preset .hegota} (run : Run config checks g ⟨.hegota, pre⟩)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (slot : advanceSlot config checks pre = .ok next) :
    RegisteredUnslashed (⟨.hegota, next⟩ : ForkedBeaconState preset) := by
  intro state same r member _ v found
  cases same
  obtain ⟨w, read, -, unslashed, -⟩ :=
    Run.registeredValidator_afterSlot run genesis caps delay slot r member
  rw [read] at found
  cases found
  exact unslashed

/-- An upgrade gives a state whose consolidation entries name unslashed sources.

Only the upgrade to Heze gives a Heze state, and it has no registration. -/
theorem upgradeNext_registeredUnslashed {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok next) : RegisteredUnslashed next.val := by
  intro state same
  obtain ⟨fork, before⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    cases same
    intro r member
    simp [upgradeHezeFields] at member
  all_goals obtain ⟨_, -, rfl⟩ := computed; cases same

/-- The share of the validator at a position, and zero past the registry. -/
private def shareAt {fork : Fork} (state : BeaconState preset fork) (epoch j : Nat) : Nat :=
  ((state.validators.data[j]?).map fun validator =>
    potentialShare validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD 0

/-- The sum of the shares over the registry. -/
private def shares {fork : Fork} (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((List.range state.validators.data.size).map (shareAt state epoch)).sum

/-- The supply potential is the slashed balances, the pending deposits and the shares. -/
private theorem supplyPotential_eq_shares {fork : Fork} (state : BeaconState preset fork)
    (epoch : Nat) :
    supplyPotential state epoch =
      slashedBalanceSum state + pendingDepositSum state + shares state epoch :=
  rfl

/-- A sum over a range rises by at most an amount when one term does and the others stay. -/
private theorem sum_range_le_add {f g : Nat → Nat} {index amount : Nat}
    (others : ∀ j, j ≠ index → f j = g j) (moved : f index ≤ g index + amount) :
    ∀ n : Nat, ((List.range n).map f).sum ≤ ((List.range n).map g).sum + amount
  | 0 => by simp
  | n + 1 => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases last : n = index
    · subst last
      have same : ((List.range n).map f).sum = ((List.range n).map g).sum :=
        congrArg List.sum (List.map_congr_left fun j member =>
          others j (Nat.ne_of_lt (List.mem_range.mp member)))
      omega
    · have earlier := sum_range_le_add others moved n
      have kept := others n last
      omega

/-- A share rises by at most what the balance rises by. -/
private theorem potentialShare_add_le (validator : Validator) (balance amount epoch : Nat) :
    potentialShare validator (balance + amount) epoch ≤
      potentialShare validator balance epoch + amount := by
  unfold potentialShare
  split
  · omega
  · split <;> omega

/-- The share of an unslashed validator is at least its balance. -/
private theorem le_potentialShare {validator : Validator} (unslashed : validator.slashed = false)
    (balance epoch : Nat) : balance ≤ potentialShare validator balance epoch := by
  unfold potentialShare
  simp only [unslashed, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

/-- A validator with no balance and no effective balance has no share. -/
private theorem potentialShare_empty {validator : Validator}
    (zero : validator.effectiveBalance = 0) (epoch : Nat) :
    potentialShare validator 0 epoch = 0 := by
  unfold potentialShare
  rw [zero]
  split
  · rfl
  · split <;> simp

/-- A share does not grow when the effective balance becomes at most the balance.

The slashed flag and the exit and withdrawable epochs must stay. -/
private theorem potentialShare_le_of_effective {v w : Validator} {balance : Nat}
    (slashed : w.slashed = v.slashed) (exit : w.exitEpoch = v.exitEpoch)
    (withdrawable : w.withdrawableEpoch = v.withdrawableEpoch)
    (effective : w.effectiveBalance.toNat ≤ balance ∨
      w.effectiveBalance.toNat ≤ v.effectiveBalance.toNat) (epoch : Nat) :
    potentialShare w balance epoch ≤ potentialShare v balance epoch := by
  unfold potentialShare
  rw [slashed, exit, withdrawable]
  split
  · exact Nat.le_refl _
  · split <;> omega

/-- What the merge keeps against the Heze state: the slashed flags, and no more shares. -/
private def MergeShares (pre state : BeaconState preset .hegota) (epoch : Nat) : Prop :=
  (∀ j : Nat, (state.validators.data[j]?).map Validator.slashed =
    (pre.validators.data[j]?).map Validator.slashed) ∧ shares state epoch ≤ shares pre epoch

/-- A share is at most the balance when the effective balance is. -/
private theorem potentialShare_le_balance {w : Validator} {x : Nat}
    (le : w.effectiveBalance.toNat ≤ x) (epoch : Nat) : potentialShare w x epoch ≤ x := by
  unfold potentialShare
  split
  · omega
  · split
    · exact Nat.le_refl _
    · exact Nat.max_le.mpr ⟨Nat.le_refl _, le⟩

/-- A transfer from an unslashed source keeps the flags and does not raise the shares (b2ac52cef).

The target gains at most the amount in its share.

The source held at least the amount, and its share was at least its balance.

Afterwards its effective balance is at most its remainder, so its share is at most that remainder.
-/
private theorem MergeShares.source_step {pre b b1 b2 b3 : BeaconState preset .hegota}
    {epoch : Nat} {e : Epoch} {target source : ValidatorIndex} {a sb bal : Gwei} {sv : Validator}
    (held : MergeShares pre b epoch)
    (unslashed : ∀ v, pre.validators.data[source.toNat]? = some v → v.slashed = false)
    (balance : getBalance b source = .ok sb) (fits : a ≤ sb)
    (inc : increaseBalance b target a = .ok b1) (dec : decreaseBalance b1 source a = .ok b2)
    (found : getValidator b2 source = .ok sv) (balOk : getBalance b2 source = .ok bal)
    (set : b2.setValidator source (sourceRecord preset e bal sv) = .ok b3) :
    MergeShares pre b3 epoch := by
  obtain ⟨insideT, sumFits, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  obtain ⟨insideS, rfl⟩ := decreaseBalance_eq_ok_iff.mp dec
  -- The balance writes keep the registry.
  have read : b.validators.data[source.toNat]? = some sv := by
    simpa [BeaconState.putBalance] using getValidator_eq_ok_iff.mp found
  have readBalance := getBalance_eq_ok_iff.mp balance
  have balRead := getBalance_eq_ok_iff.mp balOk
  -- The merge keeps the flags of the Heze state, so the source is unslashed.
  have flag : sv.slashed = false := by
    have same := held.1 source.toNat
    rw [read] at same
    cases old : pre.validators.data[source.toNat]? with
    | none =>
      rw [old] at same
      cases same
    | some v =>
      rw [old] at same
      simp only [Option.map_some, Option.some.injEq] at same
      rw [same]
      exact unslashed v old
  obtain ⟨insideV, rfl⟩ := setValidator_ok set
  have insideSource : source.toNat < b.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp read).1
  -- The target gains the amount.
  have gained : shares (b.putBalance target.toNat insideT (b.balances.data[target.toNat] + a))
      epoch ≤ shares b epoch + a.toNat := by
    unfold shares
    refine sum_range_le_add (index := target.toNat) (fun j other => ?_) ?_ _
    · unfold shareAt
      simp only [BeaconState.putBalance, Array.getElem?_set, Ne.symm other, ite_false]
    · unfold shareAt
      simp only [BeaconState.putBalance, Array.getElem?_set, ite_true,
        Array.getElem?_eq_getElem insideT, Option.map_some, Option.getD_some]
      cases b.validators.data[target.toNat]? with
      | none => exact Nat.zero_le _
      | some validator =>
        simp only [Option.map_some, Option.getD_some]
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt sumFits]
        exact potentialShare_add_le validator _ _ epoch
  -- The source's balance after the gain, at least `sb`, so at least the amount.
  have insideS' : source.toNat < b.balances.data.size := by
    simpa [BeaconState.putBalance] using insideS
  have raisedS : ((b.balances.data.set target.toNat (b.balances.data[target.toNat] + a)
      insideT)[source.toNat]'(by simpa using insideS')).toNat =
        sb.toNat + if target.toNat = source.toNat then a.toNat else 0 := by
    have sbRead : b.balances.data[source.toNat] = sb := by
      simpa [Array.getElem?_eq_getElem insideS'] using readBalance
    by_cases same : target.toNat = source.toNat
    · have eqv : target = source := UInt64.toNat_inj.mp same
      subst eqv
      simp only [ite_true, Array.getElem_set_self]
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt sumFits]
      exact congrArg (· + a.toNat) (congrArg UInt64.toNat sbRead)
    · simp only [same, ite_false, Array.getElem_set_ne insideT (by simpa using insideS') same,
        sbRead, Nat.add_zero]
  have fitsNat : a.toNat ≤ sb.toNat := UInt64.le_iff_toNat_le.mp fits
  -- What the source holds after its transfer.
  have balNat : bal.toNat = sb.toNat + (if target.toNat = source.toNat then a.toNat else 0) -
      a.toNat := by
    have := balRead
    simp only [BeaconState.putBalance, Array.getElem?_set_self, Option.some.injEq] at this
    rw [← this, Uint64.toNat_saturatingSub, raisedS]
  have record : (sourceRecord preset e bal sv).effectiveBalance.toNat ≤ bal.toNat := by
    have eq : (sourceRecord preset e bal sv).effectiveBalance =
        min sv.effectiveBalance (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) := by
      unfold sourceRecord
      split <;> rfl
    have le : bal % preset.EFFECTIVE_BALANCE_INCREMENT ≤ bal := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
      exact Nat.mod_le _ _
    have sub : (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ bal.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ le]
      omega
    rw [eq]
    exact Nat.le_trans (UInt64.le_iff_toNat_le.mp Std.min_le_right) sub
  have slashedKept : (sourceRecord preset e bal sv).slashed = sv.slashed := by
    unfold sourceRecord
    split <;> rfl
  -- The source then loses at least the amount from its share.
  have lost : shares (((b.putBalance target.toNat insideT
      (b.balances.data[target.toNat] + a)).putBalance source.toNat insideS
        (Uint64.saturatingSub (b.putBalance target.toNat insideT
          (b.balances.data[target.toNat] + a)).balances.data[source.toNat] a)).putValidator
        source.toNat insideV (sourceRecord preset e bal sv)) epoch + a.toNat ≤
      shares (b.putBalance target.toNat insideT (b.balances.data[target.toNat] + a)) epoch := by
    unfold shares
    have size : (((b.putBalance target.toNat insideT
        (b.balances.data[target.toNat] + a)).putBalance source.toNat insideS
          (Uint64.saturatingSub (b.putBalance target.toNat insideT
            (b.balances.data[target.toNat] + a)).balances.data[source.toNat] a)).putValidator
          source.toNat insideV (sourceRecord preset e bal sv)).validators.data.size =
        (b.putBalance target.toNat insideT
          (b.balances.data[target.toNat] + a)).validators.data.size := by
      simp [BeaconState.putValidator, BeaconState.putBalance]
    rw [size]
    refine sum_range_add_le (index := source.toNat) (by simpa [BeaconState.putBalance] using
      insideSource) (fun j other => ?_) ?_
    · unfold shareAt
      simp [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, Ne.symm other]
    · have after : shareAt (((b.putBalance target.toNat insideT
          (b.balances.data[target.toNat] + a)).putBalance source.toNat insideS
            (Uint64.saturatingSub (b.putBalance target.toNat insideT
              (b.balances.data[target.toNat] + a)).balances.data[source.toNat] a)).putValidator
            source.toNat insideV (sourceRecord preset e bal sv)) epoch source.toNat =
          potentialShare (sourceRecord preset e bal sv) bal.toNat epoch := by
        have := balRead
        simp only [BeaconState.putBalance] at this
        unfold shareAt
        simp [BeaconState.putValidator, BeaconState.putBalance, this]
      have before : shareAt (b.putBalance target.toNat insideT
          (b.balances.data[target.toNat] + a)) epoch source.toNat =
          potentialShare sv (sb.toNat + if target.toNat = source.toNat then a.toNat else 0)
            epoch := by
        unfold shareAt
        rw [← raisedS]
        simp only [BeaconState.putBalance]
        simp [read]
        rw [Array.getElem?_eq_getElem (by simpa using insideS')]
        rfl
      rw [after, before]
      have low := potentialShare_le_balance record epoch
      have high := le_potentialShare flag
        (sb.toNat + if target.toNat = source.toNat then a.toNat else 0) epoch
      omega
  have bound := held.2
  refine ⟨fun j => ?_, by omega⟩
  rw [← held.1 j]
  simp only [BeaconState.putValidator, BeaconState.putBalance]
  by_cases same : source.toNat = j
  · subst same
    simp [read, slashedKept]
  · simp [same]

/-- Writing a validator keeps what the merge keeps, with its effective balance bounded.

The bound is its balance, or its old effective balance.

The slashed flag and the exit and withdrawable epochs must stay. -/
private theorem MergeShares.put {pre b : BeaconState preset .hegota} {epoch i : Nat}
    {inside : i < b.validators.data.size} {v w : Validator}
    (held : MergeShares pre b epoch) (read : b.validators.data[i]? = some v)
    (slashed : w.slashed = v.slashed)
    (exit : w.exitEpoch = v.exitEpoch) (withdrawable : w.withdrawableEpoch = v.withdrawableEpoch)
    (effective : w.effectiveBalance.toNat ≤ ((b.balances.data[i]?).map (·.toNat)).getD 0 ∨
      w.effectiveBalance.toNat ≤ v.effectiveBalance.toNat) :
    MergeShares pre (b.putValidator i inside w) epoch := by
  refine ⟨fun j => ?_, Nat.le_trans ?_ held.2⟩
  · rw [← held.1 j]
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set]
    split
    · rename_i same
      subst same
      simp [read, slashed]
    · rfl
  · unfold shares
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.size_set]
    refine sum_map_le_sum_map fun j _ => ?_
    unfold shareAt
    simp only [Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set]
    split
    · rename_i same
      subst same
      simp only [read, Option.map_some, Option.getD_some]
      exact potentialShare_le_of_effective slashed exit withdrawable effective epoch
    · exact Nat.le_refl _

/-- A target's effective balance from its balance is at most that balance. -/
private theorem mergedEffective_le (balance m : Gwei) :
    (min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) m).toNat ≤ balance.toNat := by
  have le : balance % preset.EFFECTIVE_BALANCE_INCREMENT ≤ balance := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  have whole := UInt64.toNat_sub_of_le _ _ le
  rw [UInt64.min_def]
  split
  · omega
  · rename_i above
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp above)
    omega

/-- The write of one registration keeps what the merge keeps.

A target's effective balance comes from its balance; any other only falls to its cap. -/
private theorem MergeShares.registration_step {pre b b' : BeaconState preset .hegota}
    {epoch : Nat} {targets : List ValidatorIndex} {registered : Array ValidatorPQRegistration}
    {i : ValidatorIndex} {v w : Validator}
    (held : MergeShares pre b epoch) (read : getValidator b i = .ok v)
    (set : b.setValidator i w = .ok b')
    (written : ThresholdWrite targets registered b i v w) :
    MergeShares pre b' epoch := by
  obtain ⟨write, eb, -⟩ := written
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have same := write.1
  have effective : w.effectiveBalance.toNat ≤
      ((b.balances.data[i.toNat]?).map (·.toNat)).getD 0 ∨
      w.effectiveBalance.toNat ≤ v.effectiveBalance.toNat := by
    rcases eb with kept | ⟨m, -, -, (⟨-, eq⟩ | ⟨-, bal, balOk, eq⟩)⟩
    · exact .inr (by rw [kept])
    · exact .inr (by rw [eq]; exact UInt64.le_iff_toNat_le.mp Std.min_le_left)
    · refine .inl ?_
      rw [getBalance_eq_ok_iff.mp balOk, eq]
      exact mergedEffective_le bal m
  exact held.put (getValidator_eq_ok_iff.mp read) (by rw [same]) (by rw [same])
    (by rw [same]) effective

/-- Let the source of each consolidation entry be unslashed.

Then the merge at the upgrade to PQ does not raise the shares. -/
private theorem mergeConsolidationRegistrations_shares_le {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    (unslashed : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      isConsolidationEntry r = true →
        ∀ v, pre.validators.data[r.validatorIndex.toNat]? = some v → v.slashed = false)
    (epoch : Nat) : shares merged epoch ≤ shares pre epoch := by
  have start : MergeShares pre pre epoch := ⟨fun _ => rfl, Nat.le_refl _⟩
  refine (mergeConsolidationRegistrations_invariant_fits (fun b => MergeShares pre b epoch)
    (fun _ _ _ _ _ _ held read set written => held.registration_step read set written) ?_ start
    ok).1.2
  intro b source target a sb b1 b2 sv bal b' member _ held balance fits inc dec found balOk _ set
  -- The source's consolidation entry names it, so it is unslashed.
  obtain ⟨r, rIn, entry, named, -⟩ := getConsolidationTargets_mem rfl _ member
  have source := unslashed r rIn entry
  dsimp only at named
  rw [named] at source
  exact held.source_step source balance fits inc dec found balOk set

/-- The upgrade to PQ does not raise the supply potential at any epoch.

The source of each consolidation entry must be unslashed.

The merge only moves balances from unslashed sources, and caps each target at its balance.

The upgrade of the merged state carries the balances, the pending deposits and the slashings.

No share grows. -/
private theorem upgradeToPq_supplyPotential_le {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post)
    (unslashed : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      isConsolidationEntry r = true →
        ∀ v, pre.validators.data[r.validatorIndex.toNat]? = some v → v.slashed = false)
    (epoch : Nat) :
    supplyPotential post epoch ≤ supplyPotential pre epoch := by
  obtain ⟨merged, mid, merge, mok, midPost⟩ := upgradeToPq_merged ok
  -- The merge writes neither the pending deposits nor the slashings.
  have mergedLe : supplyPotential merged epoch ≤ supplyPotential pre epoch := by
    -- The filter of the upgrade keeps a sublist of the registrations, and every other field.
    have kept : ∀ r ∈ ((removeUnfinalizedRegistrations pre).validatorPqRegistrations
        (by decide)).data, isConsolidationEntry r = true → ∀ v,
        (removeUnfinalizedRegistrations pre).validators.data[r.validatorIndex.toNat]? = some v →
          v.slashed = false :=
      fun r member => unslashed r (Array.mem_filter.mp member).1
    show supplyPotential merged epoch ≤ supplyPotential (removeUnfinalizedRegistrations pre) epoch
    generalize removeUnfinalizedRegistrations pre = filtered at merge kept ⊢
    have fell := mergeConsolidationRegistrations_shares_le merge kept epoch
    obtain ⟨_, _, _, _, _, rfl⟩ := mergeConsolidationRegistrations_shape merge
    rw [supplyPotential_eq_shares, supplyPotential_eq_shares] at *
    have pending : pendingDepositSum { filtered with
        validators := ‹_›, balances := ‹_›, validatorPqRegistrations := ‹_›,
        pendingConsolidations := ‹_›, pendingPartialWithdrawals := ‹_› } =
        pendingDepositSum filtered := rfl
    have slashed : slashedBalanceSum { filtered with
        validators := ‹_›, balances := ‹_›, validatorPqRegistrations := ‹_›,
        pendingConsolidations := ‹_›, pendingPartialWithdrawals := ‹_› } =
        slashedBalanceSum filtered := rfl
    omega
  refine Nat.le_trans ?_ mergedLe
  have size := (computeValidators_spec (upgradeToPq_validators ok merge)).1
  have balances := upgradeToPq_balances ok merge
  -- The upgrade of the merged state keeps at most the pending amounts, and the slashings.
  have pending : pendingAmount (post.pendingDeposits (by decide)).data.toList ≤
      pendingAmount (merged.pendingDeposits (by decide)).data.toList := by
    subst midPost
    exact pendingAmount_le_of_amounts (upgradeToPqMerged_pendingAmounts mok)
  have slashings : post.slashings = merged.slashings := by
    subst midPost
    replace mok := upgradeToPqMerged_redraw mok
    obtain ⟨_, _, mok, -, rfl⟩ := mok
    unfold upgradeToPqMergedLookahead at mok
    obtain ⟨_, -, mok⟩ := bind_ok_iff.mp mok
    obtain ⟨_, -, mok⟩ := bind_ok_iff.mp mok
    obtain ⟨_, -, mok⟩ := bind_ok_iff.mp mok
    dsimp only at mok
    split at mok
    case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at mok
    simp only [pure, Except.pure, bind, Except.bind] at mok
    split at mok
    · cases mok
    rename_i sets setsOk
    split at mok
    · cases mok
    simp only [Except.ok.injEq] at mok
    subst mok
    rw [liftAccessor, mapError_ok_iff] at setsOk
    rw [upgradeAttestingSets_frame setsOk]
  unfold supplyPotential
  rw [slashedBalanceSum_eq_of_slashings slashings, pendingDepositSum_of_electra (fork := Fork.pq)
    (by decide), pendingDepositSum_of_electra (fork := Fork.hegota) (by decide), balances, size]
  refine Nat.add_le_add (Nat.add_le_add_left pending _) (sum_map_le_sum_map fun j _ => ?_)
  cases found : post.validators.data[j]? with
  | none => exact Nat.zero_le _
  | some w =>
    obtain ⟨v, old, slashed, effective, withdrawable, exit, -⟩ :=
      upgradeToPq_validator_bounds ok merge found
    rw [old]
    exact potentialShare_le_of_lower slashed effective withdrawable exit _ _

/-- The upgrade to the next fork raises the supply potential at any epoch by at most one amount.

That amount is what the upgrade to Electra queues for slashed validators, and zero otherwise.

The state is assumed shaped, and the caps of the preset in order.

A Heze state must name only unslashed sources in its consolidation entries. -/
theorem upgradeNext_supplyPotential_le {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (caps : CapOrder preset) (shaped : Shaped pre.state) (registered : RegisteredUnslashed pre)
    (computed : upgradeNext config checks pre = .ok next) (epoch : Nat) :
    supplyPotential next.val.state epoch ≤ supplyPotential pre.state epoch +
      if pre.fork = .dencun then slashedExcess pre.state else 0 := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- The upgrade to Altair carries the registry, the balances and the slashings.
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, balances, -⟩ := upgradeToAltair_spec upgraded
    obtain ⟨middle, folded, committee, shape⟩ := upgradeToAltair_ok upgraded
    obtain ⟨participation, rfl, -⟩ := foldlM_translateAttestation folded
    refine (supplyPotential_le_of_kept validators balances (by subst shape; rfl) ?_ epoch).trans
      (Nat.le_add_right _ _)
    rw [pendingDepositSum_of_lt (by decide), pendingDepositSum_of_lt (by decide)]
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact (supplyPotential_le_of_kept rfl rfl rfl (Nat.le_of_eq rfl) epoch).trans
      (Nat.le_add_right _ _)
  -- The upgrade to Electra queues balances, and only those of slashed validators are new.
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simpa using upgradeToElectra_supplyPotential_le caps shaped.capped upgraded epoch
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    exact (supplyPotential_le_of_kept rfl rfl rfl (Nat.le_of_eq rfl) epoch).trans
      (Nat.le_add_right _ _)
  -- The upgrade to Gloas can only remove pending deposits, when it funds builders from them.
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    unfold upgradeToGloas at upgraded
    obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨builders, pending, rfl⟩, funded⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    have empty : builderBalanceSum { upgradeFields config state root with
        ptcWindow := fun _ => window } (by decide) = 0 := rfl
    rw [empty, Nat.zero_add] at funded
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    obtain ⟨validators, balances, -⟩ := upgradeFields_lists (config := config) state root
    refine supplyPotential_le_of_kept (state := state) ?_ ?_ ?_ ?_ epoch
    · exact validators
    · exact balances
    · rfl
    refine (pendingDepositSum_of_electra (fork := .glamsterdam) (by decide)).trans_le ?_
    rw [pendingDepositSum_of_electra (state := state) (by decide)]
    exact Nat.le_trans (Nat.le_add_left _ _) funded
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨validators, balances, -⟩ := upgradeHezeFields_lists (config := config) state
    exact (supplyPotential_le_of_kept validators balances rfl (Nat.le_of_eq rfl) epoch).trans
      (Nat.le_add_right _ _)
  -- The merge moves balances from unslashed sources, and the upgrade lowers exits and withdrawals.
  --
  -- So no share grows.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToPq_supplyPotential_le upgraded (registered state rfl) epoch).trans
      (Nat.le_add_right _ _)
  all_goals simp only [upgradeNext] at computed; cases computed

/-- An upgrade before Deneb keeps the balances that the upgrade to Electra would queue. -/
private theorem upgradeNext_slashedExcess_eq {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (early : pre.fork < .dencun) (computed : upgradeNext config checks pre = .ok next) :
    slashedExcess next.val.state = slashedExcess pre.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, balances, -⟩ := upgradeToAltair_spec upgraded
    exact slashedExcess_eq_of_kept validators balances
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact slashedExcess_eq_of_kept rfl rfl
  -- From Deneb the fork is not early, and the forks of the execution layer have no upgrade.
  all_goals first
    | exact absurd early (by dsimp only; decide)
    | (simp only [upgradeNext] at computed; cases computed)

/-- The upgrades due at a slot raise the supply potential at any epoch by at most one amount.

Before Electra it is what the upgrade to Electra queues for slashed validators.

From Electra it is zero.

The upgrades before Electra keep the registry and the balances, so they keep that amount.

The state is assumed shaped, and the caps of the preset in order.

A Heze state must name only unslashed sources in its consolidation entries. -/
theorem processUpgrades_supplyPotential_le {forked after : ForkedBeaconState preset}
    (caps : CapOrder preset) (shaped : Shaped forked.state) (registered : RegisteredUnslashed forked)
    -- At Heze every registration names a validator with execution credentials and no exit.
    --
    -- So the PQ upgrade keeps the shape (spec 50179bbb9).
    (eligible : ∀ (heze : .hegota ≤ forked.fork) (before : forked.fork < .pq),
      RegisteredValidatorsEligible.Eligible forked.state ⟨heze, before⟩)
    (computed : processUpgrades config checks forked = .ok after) (epoch : Nat) :
    supplyPotential after.state epoch ≤ supplyPotential forked.state epoch +
      if forked.fork < .pectra then slashedExcess forked.state else 0 := by
  -- Before Electra the bound also counts the balances that the upgrade to Electra would queue.
  have bounded := processUpgrades_induction
    (property := fun state => Shaped state.state ∧ RegisteredUnslashed state ∧
      supplyPotential state.state epoch +
          (if state.fork < .pectra then slashedExcess state.state else 0) ≤
        supplyPotential forked.state epoch +
          (if forked.fork < .pectra then slashedExcess forked.state else 0) ∧
      ∀ (heze : .hegota ≤ state.fork) (before : state.fork < .pq),
        RegisteredValidatorsEligible.Eligible state.state ⟨heze, before⟩)
    (fun {pre post} ⟨held, unslashed, bound, eligible⟩ stepOk => by
      refine ⟨upgradeNext_shaped caps stepOk held,
        upgradeNext_registeredUnslashed stepOk, Nat.le_trans ?_ bound,
        fun heze before => (upgradeNext_registeredEligible stepOk heze before).eligible⟩
      have rise := upgradeNext_supplyPotential_le caps held unslashed stepOk epoch
      have forward := post.property
      by_cases dencun : pre.fork = .dencun
      -- The upgrade to Electra queues those balances, and none is counted after it.
      · have later : ¬post.val.fork < .pectra := by
          have after : Fork.dencun < post.val.fork := dencun ▸ forward
          revert after
          generalize post.val.fork = fork
          cases fork <;> decide
        rw [ite_eq_left dencun] at rise
        rw [ite_eq_right later, ite_eq_left (by rw [dencun]; decide)]
        omega
      · rw [ite_eq_right dencun] at rise
        by_cases early : pre.fork < .dencun
        -- An upgrade before Deneb keeps those balances.
        · have same := upgradeNext_slashedExcess_eq early stepOk
          have electra : pre.fork < .pectra :=
            Nat.lt_trans early (by decide : Fork.dencun < Fork.pectra)
          rw [ite_eq_left electra]
          split <;> omega
        -- From Electra none is counted.
        · have electra : ¬pre.fork < .pectra := by
            revert early dencun
            generalize pre.fork = fork
            cases fork <;> decide
          have later : ¬post.val.fork < .pectra := fun lt => electra (Nat.lt_trans forward lt)
          rw [ite_eq_right electra, ite_eq_right later]
          omega)
    ⟨shaped, registered, le_rfl, eligible⟩ computed
  exact (Nat.le_add_right _ _).trans bounded.2.2.1

/-- What the upgrade to Electra would queue for the slashed validators is at most the balances.

Each validator has a balance. -/
theorem slashedExcess_le_balanceSum {fork : Fork} {state : BeaconState preset fork}
    (matched : BalancesMatch state) : slashedExcess state ≤ balanceSum state := by
  have balances : balanceSum state = ((List.range state.validators.data.size).map fun j =>
      ((state.balances.data[j]?).map (·.toNat)).getD 0).sum := by
    unfold balanceSum
    rw [← matched]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i first second
      simp [Array.getElem?_eq_getElem (by simpa using first)]
  rw [balances]
  unfold slashedExcess
  -- Each validator queues at most its balance.
  refine sum_map_le_sum_map fun j _ => ?_
  cases state.validators.data[j]? with
  | none => exact Nat.zero_le _
  | some validator =>
    simp only [Option.map_some, Option.getD_some]
    unfold slashedQueued
    split
    · split
      · exact Nat.le_refl _
      · split <;> omega
    · exact Nat.zero_le _

end EthLib.Consensus
