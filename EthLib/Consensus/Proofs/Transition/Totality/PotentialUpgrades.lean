module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.Shape
public import EthLib.Consensus.Proofs.Transition.RegisteredValidators
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: only the upgrades to Electra and to Izar raise the supply potential

Most upgrades carry the registry, the balances and the slashings as they are.

The upgrade to Electra moves the balance of each validator not yet active to a pending deposit.

It also queues the excess of each compounding balance above the least balance to activate.

Before Electra each effective balance is at most that least balance, so no share grows.

A slashed validator has no share, so what the upgrade queues for it is new to the potential, once.

The upgrade to Gloas can only remove pending deposits, when it funds builders from them.

The upgrade to Izar moves balance between validators, and updates the effective balances once.

A source can lose balance and keep its effective balance, within the downward hysteresis band.

So that upgrade raises the potential by at most the band for each validator, once.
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
private theorem supplyPotential_add_slashedExcess {fork : Fork} (early : fork < .pq)
    (state : BeaconState preset fork) (epoch : Nat) :
    supplyPotential state epoch + slashedExcess state =
      slashedBalanceSum state + pendingDepositSum state + upgradeTerms state epoch := by
  unfold supplyPotential slashedExcess upgradeTerms
  rw [Nat.add_assoc (slashedBalanceSum state + pendingDepositSum state), ← List.sum_map_add]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  unfold upgradeTermAt upgradeTerm
  simp only [forkShare_of_lt_pq early]
  cases state.validators.data[j]? <;> rfl

/-- The same registry, balances and slashings, with no more queued, give no more potential. -/
private theorem supplyPotential_le_of_kept {fork post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (later : fork ≤ post)
    (validators : after.validators.data = state.validators.data)
    (balances : after.balances.data = state.balances.data)
    (slashings : after.slashings = state.slashings)
    (pending : pendingDepositSum after ≤ pendingDepositSum state) (epoch : Nat) :
    supplyPotential after epoch ≤ supplyPotential state epoch := by
  unfold supplyPotential
  rw [validators, balances, slashedBalanceSum_eq_of_slashings slashings]
  -- The shares do not grow from a fork to a later one.
  have shares := sum_map_le_sum_map (xs := List.range state.validators.data.size)
    (f := fun j => ((state.validators.data[j]?).map fun validator =>
      forkShare post validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD 0)
    (g := fun j => ((state.validators.data[j]?).map fun validator =>
      forkShare fork validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD 0)
    (fun j _ => by
      cases state.validators.data[j]? with
      | none => exact Nat.le_refl _
      | some validator => exact forkShare_le_of_fork_le later validator _ epoch)
  omega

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

/-- Queueing a validator not yet active never raises the potential plus the slashed queue. -/
private theorem queuePreActivation_step {state after : BeaconState preset .pectra}
    -- Queueing the balance of the validator at `index` takes `state` to `after`.
    {index : ValidatorIndex} (computed : queuePreActivation state (by decide) index = .ok after)
    -- An epoch at which the potential is read.
    (epoch : Nat)
    -- The validator at `index` has no activation epoch.
    (waiting : ∀ validator, state.validators.data[index.toNat]? = some validator →
      validator.activationEpoch = FAR_FUTURE_EPOCH) :
    -- The potential plus the slashed queue does not rise.
    supplyPotential after epoch + slashedExcess after ≤
        supplyPotential state epoch + slashedExcess state ∧
      -- Each activation epoch stays.
      (∀ j : Nat, (after.validators.data[j]?).map Validator.activationEpoch =
        (state.validators.data[j]?).map Validator.activationEpoch) ∧
      -- Each validator was there before, or has a zero effective balance.
      ∀ validator ∈ after.validators.data,
        validator ∈ state.validators.data ∨ validator.effectiveBalance = 0 := by
  obtain ⟨validator, balance, pending, inside₁, _, found, gotBalance, appended, set₂, shape⟩ :=
    queuePreActivation_steps computed
  obtain ⟨inside₂, rfl⟩ := setValidator_ok set₂
  have read := getValidator_eq_ok_iff.mp found
  have readBalance := getBalance_eq_ok_iff.mp gotBalance
  have inside : index.toNat < state.validators.data.size := inside₂
  -- The validator at the index has a zero effective balance, and its balance becomes zero.
  have validators : after.validators.data = state.validators.data.set index.toNat
      { validator with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH }
      inside := by
    rw [shape]
    simp [BeaconState.putValidator, BeaconState.putBalance]
  have balances : after.balances.data = state.balances.data.set index.toNat 0 inside₁ := by
    rw [shape]
    simp [BeaconState.putValidator, BeaconState.putBalance]
  have slashings : after.slashings = state.slashings := by
    rw [shape]
    rfl
  -- Its balance waits as a pending deposit.
  have pendingSum : pendingDepositSum after = pendingDepositSum state + balance.toNat := by
    have queued : after.pendingDeposits (by decide) = pending := by
      rw [shape]
    rw [pendingDepositSum_of_electra (by decide), pendingDepositSum_of_electra (by decide), queued]
    simp only [appendWithinLimit_data appended, Array.toList_push, pendingAmount, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  clear shape set₂ inside₂
  refine ⟨?_, fun j => ?_, fun member mem => ?_⟩
  · rw [supplyPotential_add_slashedExcess (by decide),
      supplyPotential_add_slashedExcess (by decide),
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

/-- Queueing a compounding excess never raises the potential plus the slashed queue. -/
private theorem queueCompoundingExcess_step {state after : BeaconState preset .pectra}
    -- Queueing the excess of the validator at `index` takes `state` to `after`.
    {index : Nat} (computed : queueCompoundingExcess state (by decide) index = .ok after)
    -- An epoch at which the potential is read.
    (epoch : Nat)
    -- Each effective balance is at most the least balance to activate.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) :
    -- The potential plus the slashed queue does not rise.
    supplyPotential after epoch + slashedExcess after ≤
        supplyPotential state epoch + slashedExcess state ∧
      -- The registry stays.
      after.validators = state.validators := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨validator, read, compounding, queueOk⟩
  · exact ⟨le_rfl, rfl⟩
  · obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps queueOk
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
      rw [supplyPotential_add_slashedExcess (by decide),
        supplyPotential_add_slashedExcess (by decide), pendingSum]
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

/-- Queueing the validators not yet active never raises the potential plus the slashed queue. -/
private theorem queuePreActivations_le
    -- Two states, and an epoch at which the potential is read.
    {start middle : BeaconState preset .pectra} (epoch : Nat)
    -- Queueing each validator not yet active, in order, takes `start` to `middle`.
    (computed : (preActivationIndices start).foldlM
      (fun state index => queuePreActivation state (by decide) index) start = .ok middle)
    -- Each effective balance is at most the least balance to activate.
    (capped : ∀ validator ∈ start.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) :
    -- The potential plus the slashed queue does not rise.
    supplyPotential middle epoch + slashedExcess middle ≤
        supplyPotential start epoch + slashedExcess start ∧
      -- Each effective balance stays at most the least balance to activate.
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
    (BeaconState.RegistryWithinLimit.indexable (start.validators.size_le (by decide))) member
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

/-- Queueing the compounding excesses never raises the potential plus the slashed queue. -/
private theorem queueCompoundingExcesses_le {start after : BeaconState preset .pectra}
    -- A list of positions, and an epoch at which the potential is read.
    {indices : List Nat} (epoch : Nat)
    -- Queueing the excess at each position, in order, takes `start` to `after`.
    (computed : indices.foldlM
      (fun state index => queueCompoundingExcess state (by decide) index) start = .ok after)
    -- Each effective balance is at most the least balance to activate.
    (capped : ∀ validator ∈ start.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat) :
    -- The potential plus the slashed queue does not rise.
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
    rw [capBoundAt_of_lt_izar (show Fork.dencun < .izar by decide)] at cap
    simp only [maxEffectiveBalanceAtFork,
      show ¬Fork.izar ≤ Fork.dencun by decide, show ¬Fork.pectra ≤ Fork.dencun by decide,
      ↓reduceIte] at cap
    omega
  have first := queuePreActivations_le epoch queued least
  have second := queueCompoundingExcesses_le epoch compounded first.2
  -- The fields carry over, with no pending deposit yet.
  refine (Nat.le_add_right _ _).trans (second.trans (first.1.trans (Nat.add_le_add
    (supplyPotential_le_of_kept (by decide) rfl rfl rfl ?_ epoch)
    (slashedExcess_eq_of_kept rfl rfl).le)))
  exact Nat.le_of_eq rfl

/-- The balances sum position by position over a registry of the same size. -/
private theorem balanceSum_eq_sum_positions {fork : Fork} {state : BeaconState preset fork}
    (matched : BalancesMatch state) :
    balanceSum state = ((List.range state.validators.data.size).map fun j =>
      ((state.balances.data[j]?).map (·.toNat)).getD 0).sum := by
  unfold balanceSum
  rw [← matched]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i first second
    simp [Array.getElem?_eq_getElem (by simpa using first)]

/-! ## The upgrade to Izar -/

/-- The most that the upgrade to Izar adds to the supply potential of a registry of a given size.

A consolidation can lower the balance of its source and leave its effective balance.

After the update, each effective balance is at most the balance and the downward band. -/
def izarPotentialRise (preset : Preset) (count : Nat) : Nat :=
  count * ((preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
    preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat)

/-- The upgrade to Izar raises the supply potential by at most the band of each old validator.

A pending deposit moves its amount to a balance, or loses it. -/
private theorem upgradeToIzar1880_supplyPotential_le {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (matched : BalancesMatch pre) (ok : upgradeToIzar1880 config pre = .ok post) (epoch : Nat) :
    supplyPotential post epoch ≤
      supplyPotential pre epoch + izarPotentialRise preset pre.validators.data.size := by
  have kept := IzarUpgradeCarried.of_ok ok
  have total := kept.supply matched
  have postMatched : BalancesMatch post :=
    ((upgradeFrame_upgradeNext (config := config) (checks := .bls) (pre := ⟨.hegota, pre⟩)
      (post := ⟨⟨.pq, post⟩, (by decide : Fork.hegota < .pq)⟩)
      (by simp [upgradeNext, ok, bind, Except.bind, pure, Except.pure])).balancesMatch matched)
  obtain ⟨extra, grown⟩ := Nat.exists_eq_add_of_le kept.registry
  rw [balanceSum_eq_sum_positions matched, balanceSum_eq_sum_positions postMatched,
    grown, List.range_add, List.map_append, List.sum_append_nat] at total
  unfold supplyPotential izarPotentialRise
  rw [slashedBalanceSum_eq_of_slashings kept.slashings, grown, List.range_add, List.map_append,
    List.sum_append_nat]
  -- The share of a new validator is at most its balance.
  have added : ((List.map (pre.validators.data.size + ·) (List.range extra)).map fun j =>
        ((post.validators.data[j]?).map fun validator =>
          forkShare .pq validator ((post.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD
            0).sum ≤
      ((List.map (pre.validators.data.size + ·) (List.range extra)).map fun j =>
        ((post.balances.data[j]?).map (·.toNat)).getD 0).sum := by
    refine sum_map_le_sum_map fun j member => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp member
    cases found : post.validators.data[pre.validators.data.size + q]? with
    | none => exact Nat.zero_le _
    | some w =>
      obtain ⟨clean, low⟩ := kept.added _ w (Nat.le_add_right _ _) found
      simp only [Option.map_some, Option.getD_some]
      refine (forkShare_le .pq w _ epoch).trans ?_
      simp only [potentialShare, clean, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  generalize band : (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
    preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat = width at *
  -- At each old position, the share and the old balance rise by at most the new balance.
  --
  -- The band comes on top.
  suffices shares : ((List.range pre.validators.data.size).map fun j =>
        ((post.validators.data[j]?).map fun validator =>
          forkShare .pq validator ((post.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD
            0).sum +
      ((List.range pre.validators.data.size).map fun j =>
        ((pre.balances.data[j]?).map (·.toNat)).getD 0).sum ≤
      ((List.range pre.validators.data.size).map fun j =>
        ((pre.validators.data[j]?).map fun validator =>
          forkShare .hegota validator ((pre.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD
            0).sum +
      ((List.range pre.validators.data.size).map fun j =>
        ((post.balances.data[j]?).map (·.toNat)).getD 0).sum +
      pre.validators.data.size * width by omega
  have flat : pre.validators.data.size * width =
      ((List.range pre.validators.data.size).map fun _ => width).sum := by simp
  rw [flat, ← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
  refine sum_map_le_sum_map fun j member => ?_
  have inside := List.mem_range.mp member
  obtain ⟨v, old⟩ : ∃ v, pre.validators.data[j]? = some v := ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨w, b, found, balance, slashed, spared, near⟩ := kept.positions j v old
  rw [band] at near
  rw [found, balance, old]
  generalize ((pre.balances.data[j]?).map (·.toNat)).getD 0 = before at *
  simp only [Option.map_some, Option.getD_some]
  -- The share after the upgrade is at most the one that reads no key.
  have share := forkShare_le .pq w b.toNat epoch
  rw [forkShare_of_lt_pq (fork := .hegota) (by decide)]
  refine (Nat.add_le_add_right share _).trans ?_
  unfold potentialShare
  rw [slashed]
  cases flag : v.slashed with
  | true =>
    have := spared flag
    simp only [↓reduceIte]
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega

/-- The upgrade to the next fork raises the supply potential at any epoch by at most one amount.

- To Electra it is what the upgrade queues for slashed validators.
- To Izar it is the downward hysteresis band for each validator.
- To any other fork it is zero.

The state is assumed shaped, and the caps of the preset in order. -/
theorem upgradeNext_supplyPotential_le {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (caps : CapOrder preset) (shaped : Shaped pre.state)
    (computed : upgradeNext config checks pre = .ok next) (epoch : Nat) :
    supplyPotential next.val.state epoch ≤ supplyPotential pre.state epoch +
      (if pre.fork = .dencun then slashedExcess pre.state
        else if pre.fork = .hegota then izarPotentialRise preset pre.state.validators.data.size
        else 0) := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- The upgrade to Altair carries the registry, the balances and the slashings.
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, balances, -⟩ := upgradeToAltair_spec upgraded
    obtain ⟨middle, folded, committee, shape⟩ := upgradeToAltair_ok upgraded
    obtain ⟨participation, rfl, -⟩ := foldlM_translateAttestation folded
    refine (supplyPotential_le_of_kept (by decide) validators balances (by subst shape; rfl) ?_
      epoch).trans
      (Nat.le_add_right _ _)
    rw [pendingDepositSum_of_lt (by decide), pendingDepositSum_of_lt (by decide)]
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact (supplyPotential_le_of_kept (by dsimp only; decide) rfl rfl rfl (Nat.le_of_eq rfl)
      epoch).trans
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
    exact (supplyPotential_le_of_kept (by dsimp only; decide) rfl rfl rfl (Nat.le_of_eq rfl)
      epoch).trans
      (Nat.le_add_right _ _)
  -- The upgrade to Gloas can only remove pending deposits, when it funds builders from them.
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨root, window, builders, pending, rfl, funded⟩ := upgradeToGloas_steps upgraded
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    obtain ⟨validators, balances, -⟩ := upgradeGloasFields_lists (config := config) state root
    refine supplyPotential_le_of_kept (state := state) (by dsimp only; decide) ?_ ?_ ?_ ?_ epoch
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
    exact (supplyPotential_le_of_kept (by decide) validators balances rfl (Nat.le_of_eq rfl)
      epoch).trans
      (Nat.le_add_right _ _)
  -- The upgrade moves balances, and a source can keep its effective balance within the band.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simpa using upgradeToIzar1880_supplyPotential_le shaped.balancesMatch upgraded epoch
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

/-- The upgrades due at a slot raise the supply potential at any epoch by at most two amounts.

Before Electra one is what the upgrade to Electra queues for slashed validators.

The other counts when the slot crosses Izar: the downward band of each validator.

The upgrades before Electra keep the registry and the balances, so they keep the first amount.

The state is assumed shaped, and the caps of the preset in order. -/
theorem processUpgrades_supplyPotential_le {forked after : ForkedBeaconState preset}
    (caps : CapOrder preset)
    -- Only a slot that crosses Izar needs Electra's largest effective balance to be at most Izar's.
    (order : forked.fork < .izar → .izar ≤ after.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (shaped : Shaped forked.state)
    (computed : processUpgrades config checks forked = .ok after) (epoch : Nat) :
    supplyPotential after.state epoch ≤ supplyPotential forked.state epoch +
      (if forked.fork < .pectra then slashedExcess forked.state else 0) +
      if forked.fork < .izar ∧ .izar ≤ after.fork then
        izarPotentialRise preset after.state.validators.data.size else 0 := by
  -- Before Electra the bound also counts the balances that the upgrade to Electra would queue.
  have bounded := processUpgrades_induction
    (property := fun state => forked.fork ≤ state.fork ∧ (state.fork ≤ after.fork →
      Shaped state.state ∧ supplyPotential state.state epoch +
          (if state.fork < .pectra then slashedExcess state.state else 0) ≤
        supplyPotential forked.state epoch +
          (if forked.fork < .pectra then slashedExcess forked.state else 0) +
          if forked.fork < .izar ∧ .izar ≤ state.fork then
            izarPotentialRise preset state.state.validators.data.size else 0))
    (fun {pre post} ⟨ordered, facts⟩ stepOk => by
      have forward := post.property
      refine ⟨Nat.le_trans ordered (Nat.le_of_lt forward), fun within => ?_⟩
      obtain ⟨held, bound⟩ := facts (Nat.le_trans (Nat.le_of_lt forward) within)
      have grows := (upgradeFrame_upgradeNext stepOk).registryGrows
      refine ⟨upgradeNext_shaped caps (fun early izar => order
        (Nat.lt_of_le_of_lt ordered early) (Nat.le_trans izar within)) stepOk held, ?_⟩
      have rise := upgradeNext_supplyPotential_le caps held stepOk epoch
      by_cases heze : pre.fork = .hegota
      -- The upgrade to Izar crosses it, and only that upgrade does.
      · have after : Fork.hegota < post.val.fork := heze ▸ forward
        have later : ¬post.val.fork < .pectra := fun lt =>
          absurd (Nat.lt_trans after lt) (by decide)
        have reached : Fork.izar ≤ post.val.fork := by
          revert after
          generalize post.val.fork = fork
          cases fork <;> decide
        have start : forked.fork < .izar :=
          Nat.lt_of_le_of_lt ordered (by rw [heze]; decide)
        rw [ite_eq_right (by rw [heze]; decide), ite_eq_left heze] at rise
        rw [ite_eq_right (show ¬(forked.fork < .izar ∧ .izar ≤ pre.fork) from fun both =>
          absurd (heze ▸ both.2) (by decide))] at bound
        rw [ite_eq_right later, ite_eq_left
          (show forked.fork < .izar ∧ .izar ≤ post.val.fork from ⟨start, reached⟩)]
        have wider : izarPotentialRise preset pre.state.validators.data.size ≤
            izarPotentialRise preset post.val.state.validators.data.size :=
          Nat.mul_le_mul_right _ grows
        omega
      have carried : (if forked.fork < .izar ∧ .izar ≤ pre.fork then
            izarPotentialRise preset pre.state.validators.data.size else 0) ≤
          if forked.fork < .izar ∧ .izar ≤ post.val.fork then
            izarPotentialRise preset post.val.state.validators.data.size else 0 := by
        split
        · rename_i both
          rw [ite_eq_left ⟨both.1, Nat.le_trans both.2 (Nat.le_of_lt forward)⟩]
          exact Nat.mul_le_mul_right _ grows
        · exact Nat.zero_le _
      refine Nat.le_trans ?_ (bound.trans (Nat.add_le_add_left carried _))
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
      · rw [ite_eq_right dencun, ite_eq_right heze] at rise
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
    ⟨Nat.le_refl _, fun _ => ⟨shaped, Nat.le_add_right _ _⟩⟩ computed
  exact (Nat.le_add_right _ _).trans (bounded.2 (Nat.le_refl _)).2

/-- What the upgrade to Electra would queue for the slashed validators is at most the balances.

Each validator has a balance. -/
theorem slashedExcess_le_balanceSum {fork : Fork} {state : BeaconState preset fork}
    (matched : BalancesMatch state) : slashedExcess state ≤ balanceSum state := by
  rw [balanceSum_eq_sum_positions matched]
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
