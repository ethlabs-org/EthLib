module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Bridge
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Exit
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Queue
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts

/-!
# A pending consolidation across the PQ upgrade

See fork.md:206–233 and 518–609 at d6491af02, and electra/beacon-chain.md:1231–1252.

The upgrade keeps the queue, and an unregistered source keeps its balances and its slashed flag.

Later, an unslashed source that can withdraw moves `min(balance, effective balance)` to its target.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {fork : Fork}

/-- The balance at a validator index as a natural number, or zero past the balances.

At Heze it is Bridge's `balanceOf`. -/
def balanceAt (s : BeaconState preset fork) (i : ValidatorIndex) : Nat :=
  ((s.balances.data[i.toNat]?).getD 0).toNat

/-! ## The upgrade -/

/-- The merge writes no pending consolidation. -/
private theorem mergeConsolidationRegistrations_pendingConsolidations
    {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    merged.pendingConsolidations = pre.pendingConsolidations := by
  obtain ⟨_, first, -, transfers, steps⟩ := mergeConsolidationRegistrations_ok ok
  have moved := (applyUpgradeConsolidations_invariant
    (fun b => b.pendingConsolidations = pre.pendingConsolidations)
    (fun _ _ _ _ _ _ _ _ _ _ held _ inc zero _ set => by
      obtain ⟨_, rfl⟩ := setValidator_ok set
      obtain ⟨_, rfl⟩ := setBalance_ok zero
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
      exact held) rfl transfers).1
  exact (upgradeRegistrationSteps_invariant
    (fun b => b.pendingConsolidations = pre.pendingConsolidations)
    (fun _ _ _ _ _ _ _ _ held _ _ set _ _ => by
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact held) moved steps).1

/-- The upgrade of a merged Heze state writes no pending consolidation. -/
private theorem upgradeToPqMerged_pendingConsolidations {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPqMerged config pre = .ok post) :
    (post.pendingConsolidations (by decide)).data =
      (pre.pendingConsolidations (by decide)).data := by
  unfold upgradeToPqMerged at ok
  obtain ⟨validators, computed, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, paymentsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, withdrawalsOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i sets setsOk
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  rw [upgradeAttestingSets_frame setsOk]
  rfl

/-- A successful upgrade to PQ keeps the pending consolidation queue, entry for entry. -/
theorem upgradeToPq_pendingConsolidations {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.pendingConsolidations (by decide)).data =
      (pre.pendingConsolidations (by decide)).data := by
  obtain ⟨merged, _, merge, upgraded, rfl⟩ := upgradeToPq_merged ok
  rw [upgradeToPqMerged_pendingConsolidations upgraded,
    mergeConsolidationRegistrations_pendingConsolidations merge]

/-- A validator without a registration is in no pair that the upgrade selects. -/
private theorem not_mem_getConsolidationTargets {pre : BeaconState preset .hegota}
    {x : ValidatorIndex}
    (unregistered : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ≠ x) :
    ∀ e ∈ getConsolidationTargets (removeUnfinalizedRegistrations pre), x ≠ e.1 ∧ x ≠ e.2 := by
  -- Both ends of a selected pair own a registration that survives the finality filter.
  have owners := getConsolidationTargets_valid
    (s := removeUnfinalizedRegistrations pre)
    (xs := ((removeUnfinalizedRegistrations pre).validatorPqRegistrations
      (by decide)).data.toList.map (·.validatorIndex))
    (fun r member => List.mem_map_of_mem (Array.mem_toList_iff.mpr member))
  intro e member
  obtain ⟨source, target, -⟩ := owners e member
  have away : ∀ i ∈ ((removeUnfinalizedRegistrations pre).validatorPqRegistrations
      (by decide)).data.toList.map (·.validatorIndex), x ≠ i := by
    intro i named
    obtain ⟨r, inside, rfl⟩ := List.mem_map.mp named
    have stored : r ∈ (pre.validatorPqRegistrations (by decide)).data := by
      simp only [Array.mem_toList_iff, Array.mem_filter] at inside
      exact inside.1
    exact fun same => unregistered r stored same.symm
  exact ⟨away _ source, away _ target⟩

/-- The merge keeps the record of a validator without a registration. -/
private theorem mergeConsolidationRegistrations_validator {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    {x : ValidatorIndex}
    (unregistered : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ≠ x) :
    merged.validators.data[x.toNat]? = pre.validators.data[x.toNat]? := by
  obtain ⟨targetOf, first, named, transfers, steps⟩ := mergeConsolidationRegistrations_ok ok
  have outside := not_mem_getConsolidationTargets unregistered
  rw [named] at outside
  -- Each transfer writes its source's record, which is not `x`.
  have moved := (applyUpgradeConsolidations_invariant (pre := removeUnfinalizedRegistrations pre)
    (fun b => b.validators.data[x.toNat]? = pre.validators.data[x.toNat]?)
    (fun _ source target _ _ _ _ _ member _ held _ inc zero _ set => by
      obtain ⟨_, rfl⟩ := setValidator_ok set
      obtain ⟨_, rfl⟩ := setBalance_ok zero
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
      have apart : source.toNat ≠ x.toNat := fun same =>
        (outside (source, target) member).1 (UInt64.toNat_inj.mp same).symm
      simpa [BeaconState.putValidator, BeaconState.putBalance, apart] using held) rfl transfers).1
  -- Each write of the threshold pass is the record of a self-registration, which is not `x`.
  have registered := upgradeValidatorRegistrations_moves transfers
  exact (upgradeRegistrationSteps_invariant
    (fun b => b.validators.data[x.toNat]? = pre.validators.data[x.toNat]?)
    (fun _ r _ _ _ _ member _ held _ _ set _ _ => by
      obtain ⟨_, rfl⟩ := setValidator_ok set
      rw [Array.mem_toList_iff, registered, upgradeValidatorRegistrations_eq_filter,
        Array.mem_filter] at member
      have stored : r ∈ (pre.validatorPqRegistrations (by decide)).data := by
        have := member.1
        simp only [Array.mem_filter] at this
        exact this.1
      have apart : r.validatorIndex.toNat ≠ x.toNat := fun same =>
        unregistered r stored (UInt64.toNat_inj.mp same)
      simpa [BeaconState.putValidator, apart] using held) moved steps).1

/-- After the filters, a validator without a registration is neither registered nor moved. -/
private theorem registeredAt_movedAt_of_unregistered {pre : BeaconState preset .hegota}
    {x : ValidatorIndex}
    (unregistered : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ≠ x) :
    registeredAt pre x.toNat = false ∧ movedAt pre x.toNat = false := by
  constructor
  · rw [Bool.eq_false_iff]
    intro registered
    rw [registeredAt, ← upgradePqDataMap_contains, Std.TreeMap.contains_eq_isSome_getElem?,
      upgradePqDataMap_getElem?, upgradePqData, Option.isSome_map,
      Option.isSome_iff_exists] at registered
    obtain ⟨t, found⟩ := registered
    rw [Array.findRev?_eq_find?_reverse] at found
    have member := Array.mem_reverse.mp (Array.mem_of_find?_eq_some found)
    have named : t.validatorIndex.toNat = x.toNat := by simpa using Array.find?_some found
    rw [upgradeValidatorRegistrations_eq_filter, Array.mem_filter] at member
    have stored := member.1
    simp only [Array.mem_filter] at stored
    exact unregistered t stored.1 (UInt64.toNat_inj.mp named)
  · rw [movedAt, List.any_eq_false]
    intro e member hit
    have same : e.1 = x := UInt64.toNat_inj.mp (by simpa using hit)
    exact (not_mem_getConsolidationTargets unregistered e member).1 same.symm

/-- The upgrade keeps an unregistered validator's effective balance, slashed flag and balance.

It moves the withdrawable epoch of an unslashed one to at most `F + delay`.

`found` assumes the index is in the registry of the Heze state `pre`. -/
theorem upgradeToPq_source_of_unregistered {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {x : ValidatorIndex}
    (unregistered : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ≠ x)
    {v : Validator} (found : pre.validators.data[x.toNat]? = some v) :
    ∃ w, post.validators.data[x.toNat]? = some w ∧ w.effectiveBalance = v.effectiveBalance ∧
      w.slashed = v.slashed ∧
      w.withdrawableEpoch.toNat =
        (if v.slashed then v.withdrawableEpoch.toNat
        else min v.withdrawableEpoch.toNat
          ((getCurrentEpoch pre).toNat +
            config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) ∧
      balanceAt post x = balanceAt pre x := by
  obtain ⟨merged, _, merge, -, -⟩ := upgradeToPq_merged ok
  have record := mergeConsolidationRegistrations_validator merge unregistered
  have inRange : x.toNat < pre.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have read : pre.validators.data[x.toNat] = v := by simpa [Array.getElem?_eq_getElem inRange]
    using found
  obtain ⟨notRegistered, notMoved⟩ := registeredAt_movedAt_of_unregistered unregistered
  obtain ⟨w, at_post, -, withdrawable⟩ :=
    upgradeToPq_epochs_of_unregistered ok inRange notRegistered notMoved
  rw [read] at withdrawable
  -- `compute_validators` keeps the effective balance and the slashed flag of the merged record.
  have computed := upgradeToPq_validators ok merge
  have sizes := (computeValidators_spec computed).1
  have inMerged : x.toNat < merged.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp (record.trans found)).1
  obtain ⟨-, effective, slashed⟩ :=
    computeValidators_kept computed x.toNat inMerged (sizes ▸ inMerged)
  have mergedRead : merged.validators.data[x.toNat] = v := by
    simpa [Array.getElem?_eq_getElem inMerged] using record.trans found
  have postRead : post.validators.data[x.toNat] = w := by
    simpa [Array.getElem?_eq_getElem (sizes ▸ inMerged : x.toNat < post.validators.data.size)]
      using at_post
  rw [mergedRead, postRead] at effective slashed
  refine ⟨w, at_post, effective, slashed, withdrawable, ?_⟩
  -- The balance: the transfers touch no pair with `x`, and the upgrade carries the merged balances.
  have balances := upgradeToPq_balances ok merge
  have moved := balanceOf_mergeConsolidationRegistrations merge
  have kept : balanceOf merged x = balanceOf pre x := by
    rw [moved, unrelatedBalance (not_mem_getConsolidationTargets unregistered)]
    rfl
  simpa [balanceAt, balanceOf, balances] using kept

/-- The Carry statement at the upgrade: the queue stays, and each pending source keeps its record.

`holds` gives the queue facts of the Heze state.

Their lift to a whole run is still open, so `holds` stays a premise.

No cap applies to the source: its balance and effective balance are those of `pre`. -/
theorem upgradeToPq_carry {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (holds : QueueHolds pre (by decide)) {p : PendingConsolidation}
    (queued : p ∈ pendingQueue pre (by decide)) {v : Validator}
    (found : pre.validators.data[p.sourceIndex.toNat]? = some v) :
    (post.pendingConsolidations (by decide)).data = (pre.pendingConsolidations (by decide)).data ∧
      ∃ w, post.validators.data[p.sourceIndex.toNat]? = some w ∧
        w.effectiveBalance = v.effectiveBalance ∧ w.slashed = v.slashed ∧
        w.withdrawableEpoch.toNat =
          (if v.slashed then v.withdrawableEpoch.toNat
          else min v.withdrawableEpoch.toNat
            ((getCurrentEpoch pre).toNat +
              config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) ∧
        balanceAt post p.sourceIndex = balanceAt pre p.sourceIndex :=
  ⟨upgradeToPq_pendingConsolidations ok, upgradeToPq_source_of_unregistered ok
    (fun _ stored => holds.source_unregistered queued stored) found⟩

/-! ## The pass over the queue -/

/-- A slashed source at the head is read and dropped: the pass goes on with the rest. -/
theorem passPendingConsolidations_cons_of_slashed {nextEpoch : Epoch}
    {state : BeaconState preset fork} {p : PendingConsolidation} (rest : List PendingConsolidation)
    {v : Validator} (found : state.validators.data[p.sourceIndex.toNat]? = some v)
    (slashed : v.slashed = true) :
    passPendingConsolidations nextEpoch state (p :: rest) =
      (passPendingConsolidations nextEpoch state rest).map fun r => (r.1, r.2 + 1) := by
  have read : getValidator state p.sourceIndex = .ok v := getValidator_eq_ok_iff.mpr found
  simp only [passPendingConsolidations, read, liftAccessor, Except.mapError, bind, Except.bind,
    slashed, ↓reduceIte, pure, Except.pure]
  cases passPendingConsolidations nextEpoch state rest <;> rfl

/-- An unslashed source at the head that cannot withdraw by `nextEpoch` stops the pass. -/
theorem passPendingConsolidations_cons_of_lt {nextEpoch : Epoch}
    {state : BeaconState preset fork} {p : PendingConsolidation} (rest : List PendingConsolidation)
    {v : Validator} (found : state.validators.data[p.sourceIndex.toNat]? = some v)
    (unslashed : v.slashed = false) (early : nextEpoch < v.withdrawableEpoch) :
    passPendingConsolidations nextEpoch state (p :: rest) = .ok (state, 0) := by
  have read : getValidator state p.sourceIndex = .ok v := getValidator_eq_ok_iff.mpr found
  simp [passPendingConsolidations, read, liftAccessor, Except.mapError, bind, Except.bind,
    unslashed, early, pure, Except.pure]

/-- An unslashed source at the head that can withdraw moves `m = min(balance, effective)`.

The source loses `m` and its target gains `m`, with no other balance and no other field changed.

The pass then goes on with the rest. -/
theorem passPendingConsolidations_cons_of_mature {nextEpoch : Epoch}
    {state after : BeaconState preset fork} {p : PendingConsolidation}
    {rest : List PendingConsolidation} {read : Nat}
    (ok : passPendingConsolidations nextEpoch state (p :: rest) = .ok (after, read))
    {v : Validator} (found : state.validators.data[p.sourceIndex.toNat]? = some v)
    (unslashed : v.slashed = false) (mature : v.withdrawableEpoch ≤ nextEpoch) :
    ∃ mid read', passPendingConsolidations nextEpoch mid rest = .ok (after, read') ∧
      read = read' + 1 ∧ mid = { state with balances := mid.balances } ∧
      ∀ i, balanceAt mid i +
          (if i = p.sourceIndex then min (balanceAt state p.sourceIndex) v.effectiveBalance.toNat
          else 0) =
        balanceAt state i +
          (if i = p.targetIndex then min (balanceAt state p.sourceIndex) v.effectiveBalance.toNat
          else 0) := by
  have readV : getValidator state p.sourceIndex = .ok v := getValidator_eq_ok_iff.mpr found
  have notLt : ¬ nextEpoch < v.withdrawableEpoch := fun lt =>
    absurd mature (UInt64.not_le.mpr lt)
  simp only [passPendingConsolidations, readV, liftAccessor, Except.mapError, bind, Except.bind,
    unslashed, notLt, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at ok
  -- The balance of the source is read, lowered, and the target's raised.
  cases hb : getBalance state p.sourceIndex with
  | error => simp [hb] at ok
  | ok b =>
  cases hl : decreaseBalance state p.sourceIndex (min b v.effectiveBalance) with
  | error => simp [hb, hl] at ok
  | ok lowered =>
  cases hr : increaseBalance lowered p.targetIndex (min b v.effectiveBalance) with
  | error => simp [hb, hl, hr] at ok
  | ok raised =>
  cases hp : passPendingConsolidations nextEpoch raised rest with
  | error => simp [hb, hl, hr, hp] at ok
  | ok result =>
  obtain ⟨afterState, read'⟩ := result
  simp [hb, hl, hr, hp] at ok
  obtain ⟨rfl, rfl⟩ := ok
  have bRead := getBalance_eq_ok_iff.mp hb
  obtain ⟨inSource, rfl⟩ := decreaseBalance_eq_ok_iff.mp hl
  obtain ⟨inTarget, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp hr
  refine ⟨_, read', hp, rfl, rfl, fun i => ?_⟩
  have sourceRead : state.balances.data[p.sourceIndex.toNat] = b := by
    simpa [Array.getElem?_eq_getElem inSource] using bRead
  have balance : balanceAt state p.sourceIndex = b.toNat := by simp [balanceAt, bRead]
  have moved : (min b v.effectiveBalance).toNat = min b.toNat v.effectiveBalance.toNat := by
    rw [UInt64.min_def]
    split <;> simp_all [UInt64.le_iff_toNat_le]; omega
  have low : (min b v.effectiveBalance).toNat ≤ b.toNat := by rw [moved]; exact Nat.min_le_left ..
  rw [balance, ← moved]
  simp only [balanceAt, BeaconState.putBalance, Array.getElem?_set, Array.getElem_set,
    sourceRead] at fits ⊢
  have sub := Uint64.toNat_saturatingSub b (min b v.effectiveBalance)
  by_cases hs : i = p.sourceIndex <;> by_cases ht : i = p.targetIndex
  · -- The source is its own target: lowered, then raised back.
    subst hs
    simp only [← ht, ↓reduceIte] at fits ⊢
    have sum : (Uint64.saturatingSub b (min b v.effectiveBalance) +
        min b v.effectiveBalance).toNat = b.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits, sub]
      omega
    simp [sum, bRead]
  · subst hs
    have away : p.targetIndex.toNat ≠ p.sourceIndex.toNat := fun same =>
      ht (UInt64.toNat_inj.mp same).symm
    simp only [away, ↓reduceIte, Option.getD_some, sub, bRead, ht]
    omega
  · subst ht
    have away : p.sourceIndex.toNat ≠ p.targetIndex.toNat := fun same =>
      hs (UInt64.toNat_inj.mp same).symm
    have inT : p.targetIndex.toNat < state.balances.data.size := by
      simpa [BeaconState.putBalance] using inTarget
    simp only [away, ↓reduceIte] at fits ⊢
    have sum : (state.balances.data[p.targetIndex.toNat] + min b v.effectiveBalance).toNat =
        state.balances.data[p.targetIndex.toNat].toNat + (min b v.effectiveBalance).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
    simp [sum, hs, Array.getElem?_eq_getElem inT]
  · have away : p.sourceIndex.toNat ≠ i.toNat := fun same => hs (UInt64.toNat_inj.mp same).symm
    have off : p.targetIndex.toNat ≠ i.toNat := fun same => ht (UInt64.toNat_inj.mp same).symm
    simp [away, off, hs, ht]

end EthLib.Consensus.MassConsolidation.Ranked
