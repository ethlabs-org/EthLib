module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Selection
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Survivors
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Serialization.Proofs.Ssz.Typed.RootedList
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import Mathlib.Data.List.Nodup

/-!
# The exit and withdrawable epochs of the PQ upgrade

The local rule after 57b4de616 leaves both epochs unchanged during transfers.

`compute_validators` then caps an unregistered validator's exit epoch at the fork epoch `F`.

It sets the withdrawable epoch of an unslashed one to `F + delay`, even an earlier one.

That is izar/fork.md:245–260 at pq-orbit 9950691c.

A successful upgrade gives Survivors' `exitAfter`, and `withdrawableAfter` below, at every index.

No premise reads an activation epoch.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base Uint64 Serialization.Ssz

variable {preset : Preset}

/-- The withdrawable epoch after transfers and key conversion, beside Survivors' `exitAfter`.

A registered or slashed validator keeps its epoch.

Any other one is withdrawable exactly `delay` epochs after the fork, even when its old epoch is
earlier. -/
def withdrawableAfter (fork delay withdrawable : Nat)
    (slashed registered : Bool) : Nat :=
  if registered || slashed then withdrawable
  else fork + delay

/-- Whether index `i` keeps a self-registration after the finality and key filters. -/
def registeredAt (pre : BeaconState preset .hegota) (i : Nat) : Bool :=
  (pqRegisteredIndices (removeUnfinalizedRegistrations pre)).contains i

/-! ## One validator through `compute_validators` -/

private theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  simp only [UInt64.min_def]
  split <;> simp_all [UInt64.le_iff_toNat_le]; omega

/-- `compute_validators` on one validator, in `Nat`: a successful call does not wrap. -/
theorem upgradePqValidator_epochs {epoch delay : Epoch} {registered : Bool}
    {v w : Validator}
    (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w.slashed = v.slashed ∧
      w.exitEpoch.toNat =
        (if registered then v.exitEpoch.toNat else min v.exitEpoch.toNat epoch.toNat) ∧
      w.withdrawableEpoch.toNat =
        (if registered || v.slashed then v.withdrawableEpoch.toNat
          else epoch.toNat + delay.toNat) := by
  cases registered
  · simp only [upgradePqValidator, Bool.false_eq_true, ite_false, pure, Except.pure] at ok
    cases h : v.slashed
    · by_cases fit : epoch.toNat + delay.toNat < 2 ^ 64 <;>
        simp [h, liftAccessor, liftArith, addChecked, fit, Except.mapError, bind, Except.bind]
          at ok
      subst ok
      simp [toNat_min, UInt64.toNat_add, Nat.mod_eq_of_lt fit]
    · simp [h, bind, Except.bind] at ok
      subst ok
      simp [toNat_min]
  · simp only [upgradePqValidator, ite_true, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp

/-- The registration pass keeps the registered indices: it keeps the registrations and the keys. -/
theorem pqRegisteredIndices_eq_of_merge {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    pqRegisteredIndices merged = pqRegisteredIndices pre := by
  unfold pqRegisteredIndices
  rw [upgradeValidatorRegistrations_merge ok]

/-! ## The upgrade -/

/-- A successful upgrade to PQ gives each validator `exitAfter` and `withdrawableAfter`.

Both read the epoch of the Heze state `pre` and the validator's record there.

`ok` assumes success, and `inRange` that index `i` is in the registry. -/
theorem upgradeToPq_epochs {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    (inRange : i < pre.validators.data.size) :
    ∃ w, post.validators.data[i]? = some w ∧
      w.exitEpoch.toNat = exitAfter (getCurrentEpoch pre).toNat
        pre.validators.data[i].exitEpoch.toNat (registeredAt pre i) false ∧
      w.withdrawableEpoch.toNat = withdrawableAfter (getCurrentEpoch pre).toNat
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
        pre.validators.data[i].withdrawableEpoch.toNat pre.validators.data[i].slashed
        (registeredAt pre i) := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok merge
  have positions := mergeConsolidationRegistrations_positions merge
  have epoch : getCurrentEpoch merged = getCurrentEpoch pre :=
    mergeConsolidationRegistrations_epoch (pre := removeUnfinalizedRegistrations pre) merge
  have registered : (pqRegisteredIndices merged).contains i = registeredAt pre i := by
    rw [registeredAt, pqRegisteredIndices_eq_of_merge merge]
  -- The filter keeps the registry, so `merged` has the indices of `pre`.
  have hi : i < merged.validators.data.size := positions.1 ▸ inRange
  obtain ⟨x, found, keep⟩ := positions.2.2 i pre.validators.data[i]
    (Array.getElem?_eq_getElem inRange)
  obtain rfl : x = merged.validators.data[i] :=
    Option.some.inj (found.symm.trans (Array.getElem?_eq_getElem hi))
  obtain ⟨outSize, each⟩ := computeValidators_spec computed
  have ho : i < post.validators.data.size := outSize ▸ hi
  obtain ⟨w, step, out⟩ := each i hi ho
  rw [epoch, registered] at step
  obtain ⟨slashed, exit, withdrawable⟩ := upgradePqValidator_epochs step
  refine ⟨_, Array.getElem?_eq_getElem ho, ?_, ?_⟩ <;>
    simp only [out, upgradeSweepThreshold_exitEpoch, upgradeSweepThreshold_withdrawableEpoch,
      upgradePqKeys_exitEpoch, upgradePqKeys_withdrawableEpoch, exit, withdrawable]
  all_goals simp [exitAfter, withdrawableAfter, keep.2.1, keep.2.2.2.2.2.1.1,
    keep.2.2.2.2.2.1.2]

/-- Every unregistered validator exits at `min(old, F)`, regardless of its balance.

It is withdrawable at its old epoch if slashed, and else at `F + delay`, even when its old epoch is
earlier. -/
theorem upgradeToPq_epochs_of_unregistered {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    (inRange : i < pre.validators.data.size) (unregistered : registeredAt pre i = false) :
    ∃ w, post.validators.data[i]? = some w ∧
      w.exitEpoch.toNat =
        min pre.validators.data[i].exitEpoch.toNat (getCurrentEpoch pre).toNat ∧
      w.withdrawableEpoch.toNat =
        if pre.validators.data[i].slashed then
          pre.validators.data[i].withdrawableEpoch.toNat
        else (getCurrentEpoch pre).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  obtain ⟨w, found, exit, withdrawable⟩ := upgradeToPq_epochs ok inRange
  rw [unregistered] at exit withdrawable
  refine ⟨w, found, by simpa [exitAfter] using exit, ?_⟩
  rw [withdrawable]
  simp [withdrawableAfter]

/-- An index registered after the filters names a self-registration that the upgrade keeps. -/
private theorem mem_of_registeredAt {pre : BeaconState preset .hegota} {i : Nat}
    (registered : registeredAt pre i = true) :
    ∃ t ∈ upgradeValidatorRegistrations (removeUnfinalizedRegistrations pre),
      t.validatorIndex.toNat = i := by
  rw [registeredAt, ← upgradePqDataMap_contains, Std.TreeMap.contains_eq_isSome_getElem?,
    upgradePqDataMap_getElem?, upgradePqData, Option.isSome_map,
    Option.isSome_iff_exists] at registered
  obtain ⟨t, found⟩ := registered
  rw [Array.findRev?_eq_find?_reverse] at found
  exact ⟨t, Array.mem_reverse.mp (Array.mem_of_find?_eq_some found),
    by simpa using Array.find?_some found⟩

/-- A self-registration that survives the filters names its validator. -/
private theorem exists_of_registeredAt {pre : BeaconState preset .hegota} {i : Nat}
    (registered : registeredAt pre i = true) :
    ∃ t ∈ (pre.validatorPqRegistrations (by decide)).data,
      t.targetIndex = t.validatorIndex ∧ t.validatorIndex.toNat = i := by
  obtain ⟨t, member, named⟩ := mem_of_registeredAt registered
  rw [upgradeValidatorRegistrations_eq_filter, Array.mem_filter] at member
  obtain ⟨stored, keep⟩ := member
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at keep
  simp only [isConsolidationEntry, bne_eq_false_iff_eq] at keep
  exact ⟨t, (Array.mem_filter.mp stored).1, keep.1, named⟩

/-- The first loop reads the validator of each registration it runs over, so each is in range. -/
private theorem lt_size_of_upgradeCredentials :
    ∀ {regs : List ValidatorPQRegistration} {first second : BeaconState preset .hegota}
      {th th' : Std.TreeMap Nat Gwei},
      regs.foldlM upgradeCredentialsStep (first, th) = .ok (second, th') →
      ∀ r ∈ regs, r.validatorIndex.toNat < first.validators.data.size
  | [], _, _, _, _, _, r, member => absurd member List.not_mem_nil
  | a :: l, first, second, th, th', ok, r, member => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨mid, thMid⟩, step, rest⟩ := ok
    obtain ⟨v, t, read, -, written⟩ := upgradeCredentialsStep_ok step
    -- The pass writes at most the validator it read, so it keeps the size.
    have size : mid.validators.data.size = first.validators.data.size := by
      rcases written with ⟨-, -, rfl, -⟩ | ⟨-, switched, kept, -⟩
      · rfl
      · cases eth1 : hasEth1WithdrawalCredential v
        · rw [kept eth1]
        · obtain ⟨inside, rfl⟩ := setValidator_ok (switched eth1)
          simp [BeaconState.putValidator]
    rcases List.mem_cons.mp member with rfl | later
    · exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)).1
    · exact size ▸ lt_size_of_upgradeCredentials rest r later

/-- A successful upgrade reads the validator of each index registered after the filters. -/
private theorem lt_size_of_registeredAt {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    (registered : registeredAt pre i = true) : i < pre.validators.data.size := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨creds, thresholds, -, credsOk, -⟩ := mergeConsolidationRegistrations_ok merge
  obtain ⟨t, member, named⟩ := mem_of_registeredAt registered
  unfold upgradeCredentials at credsOk
  rw [← Array.foldlM_toList] at credsOk
  have inside := lt_size_of_upgradeCredentials credsOk t (Array.mem_toList_iff.mpr member)
  rw [named] at inside
  exact inside

/-- With distinct owners, two stored entries of one validator index are the same entry. -/
private theorem eq_of_owner {pre : BeaconState preset .hegota}
    (owners : OwnersDistinct pre (by decide)) {r t : ValidatorPQRegistration}
    (rIn : r ∈ (pre.validatorPqRegistrations (by decide)).data)
    (tIn : t ∈ (pre.validatorPqRegistrations (by decide)).data)
    (same : r.validatorIndex.toNat = t.validatorIndex.toNat) : r = t :=
  List.inj_on_of_nodup_map owners (Array.mem_toList_iff.mpr rIn) (Array.mem_toList_iff.mpr tIn)
    (UInt64.toNat_inj.mp same)

/-- With distinct owners, a consolidation registration excludes a self-registration. -/
theorem upgradeToPq_epochs_of_stale {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (owners : OwnersDistinct pre (by decide)) {r : ValidatorPQRegistration}
    (stored : r ∈ (pre.validatorPqRegistrations (by decide)).data)
    (entry : r.targetIndex ≠ r.validatorIndex)
    (inRange : r.validatorIndex.toNat < pre.validators.data.size) :
    ∃ w, post.validators.data[r.validatorIndex.toNat]? = some w ∧
      w.exitEpoch.toNat = min pre.validators.data[r.validatorIndex.toNat].exitEpoch.toNat
        (getCurrentEpoch pre).toNat ∧
      w.withdrawableEpoch.toNat =
        if pre.validators.data[r.validatorIndex.toNat].slashed then
          pre.validators.data[r.validatorIndex.toNat].withdrawableEpoch.toNat
        else (getCurrentEpoch pre).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  refine upgradeToPq_epochs_of_unregistered ok inRange ?_
  · cases registered : registeredAt pre r.validatorIndex.toNat
    · rfl
    obtain ⟨t, tIn, self, named⟩ := exists_of_registeredAt registered
    rw [eq_of_owner owners stored tIn named.symm] at entry
    exact absurd self entry

/-- **An unslashed validator without a surviving self-registration is withdrawable at `F + delay`.**

This holds whatever its old withdrawable epoch, so also for one already withdrawable before `F`. -/
theorem upgradeToPq_withdrawable_of_unslashed {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    (inRange : i < pre.validators.data.size) (unregistered : registeredAt pre i = false)
    (unslashed : pre.validators.data[i].slashed = false) :
    ∃ w, post.validators.data[i]? = some w ∧
      w.exitEpoch.toNat =
        min pre.validators.data[i].exitEpoch.toNat (getCurrentEpoch pre).toNat ∧
      w.withdrawableEpoch.toNat = (getCurrentEpoch pre).toNat +
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  obtain ⟨w, found, exit, withdrawable⟩ :=
    upgradeToPq_epochs_of_unregistered ok inRange unregistered
  exact ⟨w, found, exit, by simpa [unslashed] using withdrawable⟩

/-- A surviving self-registration keeps both epochs. -/
theorem upgradeToPq_epochs_of_registered {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {i : Nat}
    (registered : registeredAt pre i = true) :
    ∃ v w, pre.validators.data[i]? = some v ∧ post.validators.data[i]? = some w ∧
      w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
  have inRange := lt_size_of_registeredAt ok registered
  obtain ⟨w, found, exit, withdrawable⟩ := upgradeToPq_epochs ok inRange
  simp [registered, exitAfter, withdrawableAfter] at exit withdrawable
  exact ⟨_, w, Array.getElem?_eq_getElem inRange, found, UInt64.toNat_inj.mp exit,
    UInt64.toNat_inj.mp withdrawable⟩

/-- **An applied source without a surviving self-registration exits after the upgrade.**

Its exit epoch is at most the upgrade epoch `F`, so below `FAR_FUTURE_EPOCH`.

This covers a drained source and one that keeps a remainder alike. -/
theorem upgradeToPq_exit_of_applied {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {t : ValidatorIndex × ValidatorIndex × Gwei}
    (applied : t ∈ appliedTransfers (removeUnfinalizedRegistrations pre))
    (unregistered : registeredAt pre t.1.toNat = false) :
    ∃ w, post.validators.data[t.1.toNat]? = some w ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  have below := upgradeToPq_epoch_lt ok
  have finite : ∀ w : Validator, w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH := fun w le far => by
    have := congrArg UInt64.toNat far
    simp only [FAR_FUTURE_EPOCH] at this
    rw [this] at le
    simp at le
    omega
  have inRange : t.1.toNat < pre.validators.data.size :=
    appliedTransfers_source_lt (pre := removeUnfinalizedRegistrations pre) applied
  obtain ⟨w, found, exit, -⟩ :=
    upgradeToPq_epochs_of_unregistered ok inRange unregistered
  have le : w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat := by
    rw [exit]
    exact Nat.min_le_right _ _
  exact ⟨w, found, le, finite w le⟩

/-- Distinct owners exclude self-registration for a registered source. For a queued source
the queue invariant must exclude it separately. -/
theorem registeredAt_eq_false_of_source {pre : BeaconState preset .hegota}
    (owners : OwnersDistinct pre (by decide)) {source target : ValidatorIndex}
    (excluded : ∀ q ∈ (pre.pendingConsolidations (by decide)).data,
      ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ≠ q.sourceIndex)
    (selected : (source, target) ∈ getConsolidationTargets (removeUnfinalizedRegistrations pre)) :
    registeredAt pre source.toNat = false := by
  rw [Bool.eq_false_iff]
  intro registered
  obtain ⟨t, tIn, named⟩ := mem_of_registeredAt registered
  rw [upgradeValidatorRegistrations_eq_filter, Array.mem_filter] at tIn
  obtain ⟨stored, keep⟩ := tIn
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at keep
  rcases getConsolidationTargets_mem rfl _ selected with
    ⟨r, rIn, entry, rSource, -⟩ | ⟨q, qIn, qSource, -⟩
  case inr =>
    exact excluded q qIn t (Array.mem_filter.mp stored).1
      ((UInt64.toNat_inj.mp named).trans qSource.symm)
  have same : r = t := List.inj_on_of_nodup_map
    (ownersDistinct_removeUnfinalizedRegistrations owners) (Array.mem_toList_iff.mpr rIn)
    (Array.mem_toList_iff.mpr stored) (rSource.trans (UInt64.toNat_inj.mp named).symm)
  subst same
  rw [entry] at keep
  exact Bool.noConfusion keep.1

end EthLib.Consensus.MassConsolidation.Ranked
