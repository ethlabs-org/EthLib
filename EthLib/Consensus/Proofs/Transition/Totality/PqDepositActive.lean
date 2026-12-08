module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Proofs.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochPending
import Batteries.Data.UInt

/-!
# The active set that PQ pending deposits leave

A PQ credit never adds a validator to the active set of the current epoch.

A new validator and a validator that takes a seat activate at a later epoch.

A replaced validator stays active until its handover, which is also later.

So the active total that sets the churn of a credit stays below its value at the epoch input.
-/

@[expose] public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- Each validator active at an epoch after is active before, with at most its effective balance. -/
def ActiveDominated (epoch : Epoch) (before after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), after.validators.data[i]? = some v →
    isActiveValidatorAtFork fork v epoch = true →
    ∃ w, before.validators.data[i]? = some w ∧ isActiveValidatorAtFork fork w epoch = true ∧
      v.effectiveBalance.toNat ≤ w.effectiveBalance.toNat

theorem ActiveDominated.refl (epoch : Epoch) (state : BeaconState preset fork) :
    ActiveDominated epoch state state :=
  fun _ _ found active => ⟨_, found, active, Nat.le_refl _⟩

theorem ActiveDominated.trans {epoch : Epoch} {a b c : BeaconState preset fork}
    (first : ActiveDominated epoch a b) (second : ActiveDominated epoch b c) :
    ActiveDominated epoch a c := by
  intro i v found active
  obtain ⟨w, foundB, activeB, le⟩ := second i v found active
  obtain ⟨x, foundA, activeA, le'⟩ := first i w foundB activeB
  exact ⟨x, foundA, activeA, le.trans le'⟩

/-- A step that keeps the registry keeps the active set. -/
private theorem ActiveDominated.of_validators {epoch : Epoch} {a b : BeaconState preset fork}
    (same : b.validators = a.validators) : ActiveDominated epoch a b := by
  intro i v found active
  rw [same] at found
  exact ⟨v, found, active, Nat.le_refl _⟩

/-- Appending an inactive validator keeps the active set. -/
private theorem ActiveDominated.of_push {epoch : Epoch} {a b : BeaconState preset fork}
    {new : Validator}
    (pushed : b.validators.data = a.validators.data.push new)
    (inactive : isActiveValidatorAtFork fork new epoch = false) : ActiveDominated epoch a b := by
  intro i v found active
  rw [pushed, Array.getElem?_push] at found
  split at found
  · cases found
    rw [inactive] at active
    cases active
  · exact ⟨v, found, active, Nat.le_refl _⟩

/-- The registry after a write of one validator, read position by position. -/
private def Writes (before after : BeaconState preset fork) (i : Nat) (w : Validator) : Prop :=
  ∀ j, after.validators.data[j]? =
    if i = j then (if i < before.validators.data.size then some w else none)
    else before.validators.data[j]?

/-- Rewriting one validator keeps the active set, if it is dominated by its original. -/
private theorem ActiveDominated.set {epoch : Epoch} {a b c : BeaconState preset fork}
    (first : ActiveDominated epoch a b) {i : Nat} {w : Validator} (written : Writes b c i w)
    (read : isActiveValidatorAtFork fork w epoch = true →
      ∃ o, a.validators.data[i]? = some o ∧ isActiveValidatorAtFork fork o epoch = true ∧
        w.effectiveBalance.toNat ≤ o.effectiveBalance.toNat) :
    ActiveDominated epoch a c := by
  intro j v found active
  rw [written j] at found
  by_cases same : i = j
  · subst j
    simp only [ite_true] at found
    split at found
    · cases found
      exact read active
    · cases found
  · simp only [same, ite_false] at found
    exact first j v found active

private theorem setValidatorAt_writes {a b : BeaconState preset fork} {i : Nat} {w : Validator}
    (set : a.setValidatorAt i w = .ok b) : Writes a b i w := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j
  simp [BeaconState.putValidator, Array.getElem?_set, inside]

private theorem setValidator_writes {a b : BeaconState preset fork} {i : ValidatorIndex}
    {w : Validator} (set : a.setValidator i w = .ok b) : Writes a b i.toNat w := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  intro j
  simp [BeaconState.putValidator, Array.getElem?_set, inside]

/-- A validator that activates after an epoch is not active at it. -/
private theorem inactive_of_later {epoch : Epoch} {v : Validator}
    (later : epoch < v.activationEpoch) :
    isActiveValidatorAtFork fork v epoch = false := by
  have not : ¬ v.activationEpoch ≤ epoch := UInt64.not_le.mpr later
  simp [isActiveValidatorAtFork, isActiveValidator, not]

/-- The activity test of PQ is the one of the replacement. -/
private theorem active_eq_atFork (pq : .pq ≤ fork) (v : Validator) (epoch : Epoch) :
    active v epoch = isActiveValidatorAtFork fork v epoch := by
  simp [active, replaced, isActiveValidatorAtFork, pq]

/-- A booking of one validator activates it after the current epoch, and keeps the active set. -/
private theorem moveToActiveValidator_dominated {perEpoch amount forkEpoch : UInt64}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (moved : moveToActiveValidator perEpoch s electra index amount forkEpoch = .ok (t, epoch)) :
    getCurrentEpoch s < epoch ∧ ActiveDominated (getCurrentEpoch s) s t := by
  have first := moved
  simp only [moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at first
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, before, found, entered, set, rfl, rfl⟩ := first
  have started := (computeActivationExitEpoch_ok_iff.mp firstOk)
  have later := (churnQueue_spend queued).1
  have after : getCurrentEpoch s < atEpoch := by
    rw [UInt64.lt_iff_toNat_lt]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
    omega
  refine ⟨after, ?_⟩
  have written := setValidator_writes set
  refine ActiveDominated.set (b := s) (ActiveDominated.refl _ s) written ?_
  intro active
  rw [inactive_of_later (by exact after)] at active
  cases active

/-- A schedule activates the entrant after the current epoch, and keeps the active set. -/
private theorem schedule_dominated {perEpoch amount forkEpoch : UInt64}
    {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {path : Admission} {epoch : Epoch}
    (booked : schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    getCurrentEpoch s < epoch ∧ ActiveDominated (getCurrentEpoch s) s t := by
  unfold schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  obtain ⟨later, dom⟩ := moveToActiveValidator_dominated moved
  obtain ⟨_, entered, _, read, assigned, _⟩ := moveToActiveValidator_entry moved
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨later, dom⟩
  | newValidator =>
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at rest
    obtain ⟨v, atIndex, _, _, _, set, rfl, rfl⟩ := rest
    rw [read] at atIndex
    cases atIndex
    refine ⟨later, ActiveDominated.set (b := mid) dom (setValidator_writes set) ?_⟩
    intro active
    rw [inactive_of_later (v := { entered with activationEligibilityEpoch := _ })
      (by rw [← assigned] at later; exact later)] at active
    cases active

/-- A replacement activates the entrant after the current epoch.

The outgoing validator stays active at the current epoch, with its balance. -/
private theorem replaceSmallest_dominated (pq : .pq ≤ fork) {perEpoch amount forkEpoch : UInt64}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : Admission} {won : Bool}
    (run : replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (t, won)) :
    ActiveDominated (getCurrentEpoch s) s t := by
  unfold replaceSmallest at run
  split at run
  · cases run
    exact ActiveDominated.refl _ _
  split at run
  · rename_i old i chosen
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨mid, a⟩, scheduled, _, set, rfl, _⟩ := run
    obtain ⟨_, dom⟩ := schedule_dominated scheduled
    obtain ⟨found, replaceable, _⟩ := replacementTarget_best chosen
    refine ActiveDominated.set dom (setValidatorAt_writes set) fun _ => ⟨old, found, ?_, ?_⟩
    · have activeOld : active old (getCurrentEpoch s) = true := by
        simp only [PqDeposits.replaceable, Bool.and_eq_true] at replaceable
        exact replaceable.1.1
      rwa [active_eq_atFork pq] at activeOld
    · exact Nat.le_refl _
  · cases run
    exact ActiveDominated.refl _ _

/-- Bound the current active total by the input registry, not by the sum of an enlarged registry.

Only indices that actually contribute to the current draw need their original balance bound. -/
private theorem activeTotal_le_input {s input : BeaconState preset fork} {total : Gwei}
    (active : getTotalActiveBalance s = .ok total)
    (kept : ∀ i ∈ getActiveValidatorIndices s (getCurrentEpoch s),
      balanceAt s i.toNat ≤ balanceAt input i.toNat) :
    total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum input) := by
  obtain ⟨_, fits, rfl⟩ := getTotalBalance_ok_iff.mp (getTotalActiveBalance_ok active)
  rw [UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
  apply max_le_max le_rfl
  let indices := getActiveValidatorIndices s (getCurrentEpoch s)
  have compare : Models.stake (fun i : UInt64 => balanceAt s i.toNat) indices.toFinset ≤
      Models.stake (fun i : UInt64 => balanceAt input i.toNat) indices.toFinset :=
    Finset.sum_le_sum fun i hi => kept i (List.mem_toFinset.mp hi)
  rw [sumMarked_markIndices_eq_stake]
  apply compare.trans
  rw [← sumMarked_markIndices_eq_stake, sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
  apply sum_map_le_sum_map
  intro j _
  split <;> omega

/-- The active total of a state whose active set the input dominates is at most the input's sum.

The sum is that of the effective balances. -/
theorem activeTotal_le_of_dominated {epoch : Epoch} {input s : BeaconState preset fork}
    {total : Gwei} (within : s.RegistryWithinLimit) (same : getCurrentEpoch s = epoch)
    (dominated : ActiveDominated epoch input s) (active : getTotalActiveBalance s = .ok total) :
    total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum input) := by
  refine activeTotal_le_input active fun i hi => ?_
  simp only [getActiveValidatorIndices, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, List.mem_zipIdx_iff_getElem?, Prod.exists] at hi
  obtain ⟨v, position, found, isActive, rfl⟩ := hi
  have found : s.validators.data[position]? = some v := by simpa using found
  have inside : position < s.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  rw [toNat_toUInt64_of_lt within inside]
  obtain ⟨w, foundInput, _, le⟩ := dominated position v found (same ▸ isActive)
  simp only [balanceAt, found, foundInput, Option.map_some, Option.getD_some]
  exact le

end EthLib.Consensus.PqDeposits

namespace EthLib.Consensus

open Base Uint64 PqDeposits

variable {preset : Preset} {fork : Base.Fork}

/-- A PQ credit adds no validator to the active set of the current epoch.

A new validator is not active, and the exit of one that fails to enter is a write to it.

A booking activates the entrant later, and a replaced validator stays active until its handover.

The current epoch must not be the last one, since the epoch of a new validator is the last. -/
theorem applyPendingDepositPq_activeDominated {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {d : PendingDeposit}
    (live : (getCurrentEpoch s).toNat + 1 < 2 ^ 64)
    (ok : applyPendingDepositPq config checks s pq d = .ok t) :
    ActiveDominated (getCurrentEpoch s) s t := by
  unfold applyPendingDepositPq at ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, _, top⟩ := ok
    unfold applyTopUp at top
    obtain ⟨u, raised, rest⟩ := bind_ok_iff.mp top
    obtain ⟨v, _, rest⟩ := bind_ok_iff.mp rest
    have credited : ActiveDominated (getCurrentEpoch s) s u :=
      ActiveDominated.of_validators (increaseBalance_validators raised)
    have slotU : getCurrentEpoch u = getCurrentEpoch s := by
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      rfl
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replaced, rfl⟩ := rest
      have booked := replaceSmallest_dominated pq replaced
      rw [slotU] at booked
      exact credited.trans booked
    · cases rest
      exact credited
  · obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp ok
    cases creates
    · cases rest
      exact ActiveDominated.refl _ _
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨i, indexOk, added, add, v, found, branch⟩ := rest
    -- The new validator is not active, since it activates at the last epoch.
    have pushed := addValidatorToRegistry_validators_eq_push add
    have slot : getCurrentEpoch added = getCurrentEpoch s := by
      simp only [getCurrentEpoch, addValidatorToRegistry_slot add]
    have far : getCurrentEpoch s < FAR_FUTURE_EPOCH := by
      rw [UInt64.lt_iff_toNat_lt]
      have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by
        simp [FAR_FUTURE_EPOCH, UInt64.toNat_ofNat]
      omega
    have inactive : isActiveValidatorAtFork fork
        (getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount)
        (getCurrentEpoch s) = false := inactive_of_later far
    have added_dom : ActiveDominated (getCurrentEpoch s) s added :=
      ActiveDominated.of_push pushed inactive
    -- It is the validator at the new index.
    have atNew : v = getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials
        d.amount := by
      have read := getValidator_eq_ok_iff.mp found
      have index := (getIndexForNewValidator_ok_iff.mp indexOk).2
      rw [pushed, index, Array.getElem?_push] at read
      simpa using read.symm
    have exit {w : Validator} {u : BeaconState preset fork}
        (set : added.setValidator i w = .ok u) (same : w.activationEpoch = v.activationEpoch) :
        ActiveDominated (getCurrentEpoch s) s u := by
      refine ActiveDominated.set added_dom (setValidator_writes set) fun active => ?_
      rw [inactive_of_later (v := w) (by rw [same, atNew]; exact far)] at active
      cases active
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
      cases won
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at finish
        obtain ⟨_, _, set⟩ := finish
        exact exit set rfl
      · cases finish
        have replaced := replaceSmallest_dominated pq replace
        rw [slot] at replaced
        exact added_dom.trans (replaced.trans (ActiveDominated.of_validators rfl))
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, set⟩ := branch
      exact exit set rfl

/-- A new validator is not active at an epoch before the last one. -/
private theorem inactive_new_validator {preset : Preset} {fork : Base.Fork} {epoch : Epoch}
    (live : epoch.toNat + 1 < 2 ^ 64) (pubkey : Cryptography.Bls.BLSPubkey)
    (credentials : Bytes32) (amount : Gwei) :
    isActiveValidatorAtFork fork (getValidatorFromDeposit preset fork pubkey credentials amount)
      epoch = false := by
  refine inactive_of_later ?_
  rw [UInt64.lt_iff_toNat_lt]
  have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by
    simp [FAR_FUTURE_EPOCH, UInt64.toNat_ofNat]
  change epoch.toNat < FAR_FUTURE_EPOCH.toNat
  omega

/-- The active total after a new validator is at most the input's sum of effective balances.

The active set of the state before it must be dominated by the input. -/
theorem activeTotal_addValidator_le_input {input s added : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei} {total : Gwei}
    (dominated : ActiveDominated (getCurrentEpoch s) input s)
    (live : (getCurrentEpoch s).toNat + 1 < 2 ^ 64) (within : added.RegistryWithinLimit)
    (add : addValidatorToRegistry s pubkey credentials amount = .ok added)
    (active : getTotalActiveBalance added = .ok total) :
    total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum input) := by
  have slot : getCurrentEpoch added = getCurrentEpoch s := by
    simp only [getCurrentEpoch, addValidatorToRegistry_slot add]
  refine activeTotal_le_of_dominated within slot (dominated.trans
    (ActiveDominated.of_push (addValidatorToRegistry_validators_eq_push add)
      (inactive_new_validator live pubkey credentials amount))) active

end EthLib.Consensus
