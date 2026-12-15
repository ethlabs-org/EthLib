module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Selection
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Survivors
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Serialization.Proofs.Ssz.Typed.RootedList
import Mathlib.Data.List.Nodup

/-!
# The exit and withdrawable epochs of the PQ upgrade

The upgrade exits a drained source at the fork epoch `F` (fork.md:104–123 at b2ac52cef).

`compute_validators` then caps an unregistered validator's epochs (fork.md:297–334).

A successful upgrade gives Survivors' `exitAfter`, and `withdrawableAfter` below, at every index.

No premise reads an activation epoch.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base Uint64 Serialization.Ssz

variable {preset : Preset}

/-- The withdrawable epoch after transfers and key conversion, beside Survivors' `exitAfter`.

A moved source is withdrawable at the fork, even when slashed or registered.

Otherwise, a registered or slashed one keeps its epoch.

Any other one is withdrawable `delay` epochs after the fork at the latest. -/
def withdrawableAfter (fork delay withdrawable : Nat) (slashed registered moved : Bool) : Nat :=
  if moved then fork
  else if registered || slashed then withdrawable
  else min withdrawable (fork + delay)

/-- Whether index `i` keeps a self-registration after the finality and key filters. -/
def registeredAt (pre : BeaconState preset .hegota) (i : Nat) : Bool :=
  (pqRegisteredIndices (removeUnfinalizedRegistrations pre)).contains i

/-- The sources that a fold of transfers drains, in order: those left with no balance.

From b2ac52cef only a drained source exits in `apply_upgrade_consolidation`. -/
def drainedFold : BeaconState preset .hegota → List (ValidatorIndex × ValidatorIndex × Gwei) →
    List ValidatorIndex
  | _, [] => []
  | b, t :: ts =>
    match applyUpgradeConsolidation b t.1 t.2.1 t.2.2 with
    | .ok b' =>
      (if (b'.balances.data[t.1.toNat]?).getD 0 = 0 then [t.1] else []) ++ drainedFold b' ts
    | .error _ => []

/-- Whether the registration pass on `s` drains index `i`: it is a source left with no balance. -/
def drainedAt (s : BeaconState preset .hegota) (i : Nat) : Bool :=
  match upgradeCredentials s with
  | .ok (creds, _) => (drainedFold creds (appliedTransfers s)).any (·.toNat == i)
  | .error _ => false

/-- Whether index `i` is a source that the upgrade drains (b2ac52cef).

A source that keeps a remainder is not moved here: `compute_validators` exits it, unregistered.

A skipped pair moves nothing, so its source is not moved either. -/
def movedAt (pre : BeaconState preset .hegota) (i : Nat) : Bool :=
  drainedAt (removeUnfinalizedRegistrations pre) i

/-- A drained source is the source of an applied transfer. -/
theorem mem_drainedFold : ∀ {b : BeaconState preset .hegota}
    {ts : List (ValidatorIndex × ValidatorIndex × Gwei)} {i : ValidatorIndex},
    i ∈ drainedFold b ts → ∃ t ∈ ts, t.1 = i
  | _, [], _, member => by simp [drainedFold] at member
  | b, t :: ts, i, member => by
    unfold drainedFold at member
    split at member
    · rename_i b' _
      rcases List.mem_append.mp member with here | later
      · split at here
        · exact ⟨t, List.mem_cons_self, (List.mem_singleton.mp here).symm⟩
        · cases here
      · obtain ⟨u, uIn, named⟩ := mem_drainedFold later
        exact ⟨u, List.mem_cons_of_mem _ uIn, named⟩
    · cases member

/-- A moved index is the source of an applied pair. -/
theorem movedAt_source {pre : BeaconState preset .hegota} {i : Nat} (moved : movedAt pre i = true) :
    ∃ p ∈ appliedConsolidations (removeUnfinalizedRegistrations pre), p.1.toNat = i := by
  unfold movedAt drainedAt at moved
  split at moved
  · obtain ⟨j, jIn, same⟩ := List.any_eq_true.mp moved
    obtain ⟨t, tIn, rfl⟩ := mem_drainedFold jIn
    exact ⟨(t.1, t.2.1), mem_appliedConsolidations_of_transfer tIn, by simpa using same⟩
  · cases moved

/-! ## One validator through `compute_validators` -/

private theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  simp only [UInt64.min_def]
  split <;> simp_all [UInt64.le_iff_toNat_le]; omega

/-- `compute_validators` on one validator, in `Nat`: a successful call does not wrap. -/
theorem upgradePqValidator_epochs {epoch delay : Epoch} {registered : Bool} {v w : Validator}
    (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w.slashed = v.slashed ∧
      w.exitEpoch.toNat =
        (if registered then v.exitEpoch.toNat else min v.exitEpoch.toNat epoch.toNat) ∧
      w.withdrawableEpoch.toNat =
        (if registered || v.slashed then v.withdrawableEpoch.toNat
          else min v.withdrawableEpoch.toNat (epoch.toNat + delay.toNat)) := by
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

/-! ## The registration pass -/

/-- The record fields that the threshold pass keeps: the key, both epochs and the slashed flag. -/
private abbrev kept (v : Validator) : Cryptography.Bls.BLSPubkey × Epoch × Epoch × Bool :=
  (v.pubkey, v.exitEpoch, v.withdrawableEpoch, v.slashed)


/-- A successful transfer rewrites only its source's record, as `sourceRecord` does.

It keeps the key and the slashed flag.

A drained source exits at the current epoch, and one with a remainder keeps both epochs. -/
private theorem applyUpgradeConsolidation_validators {b b' : BeaconState preset .hegota}
    {source target : ValidatorIndex} {amount : Gwei}
    (ok : applyUpgradeConsolidation b source target amount = .ok b') :
    getCurrentEpoch b' = getCurrentEpoch b ∧
      b'.validatorPqRegistrations = b.validatorPqRegistrations ∧
      b'.validators.data.size = b.validators.data.size ∧
      (∃ v, b.validators.data[source.toNat]? = some v ∧
        b'.validators.data[source.toNat]? = some (sourceRecord preset (getCurrentEpoch b)
          ((b'.balances.data[source.toNat]?).getD 0) v)) ∧
      ∀ j : Nat, j ≠ source.toNat → b'.validators.data[j]? = b.validators.data[j]? := by
  obtain ⟨b1, b2, sv, bal, inc, dec, svOk, balOk, -, set⟩ := applyUpgradeConsolidation_ok ok
  obtain ⟨_, set1⟩ := increaseBalance_ok inc
  obtain ⟨_, rfl⟩ := setBalance_ok set1
  unfold decreaseBalance at dec
  simp only [bind_ok_iff] at dec
  obtain ⟨_, -, zero⟩ := dec
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  have balRead := getBalance_eq_ok_iff.mp balOk
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidatorAt_eq_ok_iff.mp ((getValidator_eq_getValidatorAt _ _) ▸ svOk)
  refine ⟨by simp [getCurrentEpoch, BeaconState.putValidator, BeaconState.putBalance], rfl,
    by simp [BeaconState.putValidator, BeaconState.putBalance], ⟨sv, ?_, ?_⟩, fun j other => ?_⟩
  · simpa [BeaconState.putBalance] using read
  · have balRead' : ((BeaconState.putValidator _ _ inside (sourceRecord preset (getCurrentEpoch b)
        bal sv)).balances.data[source.toNat]?).getD 0 = bal := by
      simp only [BeaconState.putValidator] at balRead ⊢
      rw [balRead]; rfl
    rw [balRead']
    simp [BeaconState.putValidator]
  · simp [BeaconState.putValidator, BeaconState.putBalance, Ne.symm other]

/-- A successful fold of transfers exits each source it drains at the epoch `F` it runs at.

It keeps the key, both epochs and the slashed flag of every other record.

That includes a source that keeps a remainder.

It also keeps the registrations and the size of the registry. -/
private theorem foldlM_applyUpgradeConsolidation_validators {F : Epoch} :
    ∀ {es : List (ValidatorIndex × ValidatorIndex × Gwei)} {b b' : BeaconState preset .hegota},
      getCurrentEpoch b = F →
      es.foldlM (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) b = .ok b' →
      b'.validatorPqRegistrations = b.validatorPqRegistrations ∧
        b'.validators.data.size = b.validators.data.size ∧
        (∀ j : Nat, (b'.validators.data[j]?).map Validator.pubkey =
          (b.validators.data[j]?).map Validator.pubkey) ∧
        (∀ j : Nat, (drainedFold b es).any (·.toNat == j) = true →
          ∃ v, b'.validators.data[j]? = some v ∧ v.exitEpoch = F ∧ v.withdrawableEpoch = F) ∧
        ∀ j : Nat, (drainedFold b es).any (·.toNat == j) = false →
          (b'.validators.data[j]?).map kept = (b.validators.data[j]?).map kept
  | [], b, b', _, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp [drainedFold]
  | t :: es, b, b', epoch, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, step, rest⟩ := ok
    obtain ⟨midEpoch, midRegs, midSize, ⟨v, read, written⟩, others⟩ :=
      applyUpgradeConsolidation_validators step
    obtain ⟨regs, size, keys, moved, keptRest⟩ :=
      foldlM_applyUpgradeConsolidation_validators (midEpoch.trans epoch) rest
    have drained : drainedFold b (t :: es) =
        (if (mid.balances.data[t.1.toNat]?).getD 0 = 0 then [t.1] else []) ++
          drainedFold mid es := by
      simp [drainedFold, step]
    rw [drained]
    -- The step writes only the source, as `sourceRecord`, so the key stays.
    --
    -- The epochs stay or become `F`.
    have sourceKey : (sourceRecord preset (getCurrentEpoch b)
        ((mid.balances.data[t.1.toNat]?).getD 0) v).pubkey = v.pubkey := by
      unfold sourceRecord; split <;> rfl
    have midKeys : ∀ j : Nat, (mid.validators.data[j]?).map Validator.pubkey =
        (b.validators.data[j]?).map Validator.pubkey := by
      intro j
      by_cases same : j = t.1.toNat
      · subst same; rw [read, written]; simp [sourceKey]
      · rw [others j same]
    refine ⟨regs.trans midRegs, size.trans midSize, fun j => (keys j).trans (midKeys j), ?_, ?_⟩
    · intro j named
      simp only [List.any_append, Bool.or_eq_true] at named
      cases later : (drainedFold mid es).any (·.toNat == j)
      · rw [later] at named
        split at named
        · rename_i empty
          have same : t.1.toNat = j := by simpa using named
          subst same
          have kept' := keptRest t.1.toNat later
          rw [written] at kept'
          cases found : b'.validators.data[t.1.toNat]? with
          | none => simp [found] at kept'
          | some w =>
            simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at kept'
            refine ⟨w, rfl, ?_, ?_⟩
            · rw [kept'.2.1]; unfold sourceRecord; simp [empty, epoch]
            · rw [kept'.2.2.1]; unfold sourceRecord; simp [empty, epoch]
        · simp at named
      · exact moved j later
    · intro j unnamed
      simp only [List.any_append, Bool.or_eq_false_iff] at unnamed
      rw [keptRest j unnamed.2]
      by_cases same : j = t.1.toNat
      · subst same
        -- The source keeps a remainder here, so the step keeps its epochs.
        have full : ¬ (mid.balances.data[t.1.toNat]?).getD 0 = 0 := by
          intro empty
          have := unnamed.1
          simp [empty] at this
        rw [read, written]
        unfold sourceRecord
        simp [full]
      · rw [others j same]

/-- The registrations, the size of the registry and the fields of `kept` are those of `first`. -/
private def KeptFrom (first b : BeaconState preset .hegota) : Prop :=
  b.validatorPqRegistrations = first.validatorPqRegistrations ∧
    b.validators.data.size = first.validators.data.size ∧
    ∀ j : Nat, (b.validators.data[j]?).map kept = (first.validators.data[j]?).map kept

/-- A write of the first or third loop keeps `KeptFrom`. -/
private theorem KeptFrom.write {targets : List ValidatorIndex}
    {registered : Array ValidatorPQRegistration} {first b b' : BeaconState preset .hegota}
    {i : ValidatorIndex} {v w : Validator} (held : KeptFrom first b)
    (read : getValidator b i = .ok v) (set : b.setValidator i w = .ok b')
    (written : ThresholdWrite targets registered b i v w) : KeptFrom first b' := by
  obtain ⟨regs, size, held⟩ := held
  obtain ⟨⟨write, -⟩, -⟩ := written
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidatorAt_eq_ok_iff.mp ((getValidator_eq_getValidatorAt _ _) ▸ read)
  -- The write keeps every field of `kept`.
  have same : kept w = kept v := by
    rw [write]
  refine ⟨regs, by simpa [BeaconState.putValidator] using size, fun j => ?_⟩
  by_cases here : j = i.toNat
  · subst here
    rw [← held, read]
    simp [BeaconState.putValidator, same]
  · rw [← held]
    simp [BeaconState.putValidator, Ne.symm here]

/-- A successful registration pass exits each source it drains at the epoch of `pre`.

It keeps the keys, the registrations and the size of the registry.

It keeps the epochs and the slashed flag of every other validator.

That includes a source with a remainder. -/
private theorem mergeConsolidationRegistrations_validators {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    merged.validatorPqRegistrations = pre.validatorPqRegistrations ∧
      merged.validators.data.size = pre.validators.data.size ∧
      (∀ j : Nat, (merged.validators.data[j]?).map Validator.pubkey =
        (pre.validators.data[j]?).map Validator.pubkey) ∧
      (∀ j : Nat, drainedAt pre j = true →
        ∃ v, merged.validators.data[j]? = some v ∧
          v.exitEpoch = getCurrentEpoch pre ∧ v.withdrawableEpoch = getCurrentEpoch pre) ∧
      ∀ j : Nat, drainedAt pre j = false →
        (merged.validators.data[j]?).map kept = (pre.validators.data[j]?).map kept := by
  obtain ⟨creds, thresholds, first, credsOk, -, transfers, steps⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨⟨regs0, size0, kept0⟩, slot0, good⟩ := upgradeCredentials_invariant (targets := [])
    (KeptFrom pre) (fun _ _ _ _ _ _ held read set written => held.write read set written)
    ⟨rfl, rfl, fun _ => rfl⟩ credsOk
  have epoch0 : getCurrentEpoch creds = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot0]
  obtain ⟨regs1, size1, keys1, moved1, kept1⟩ :=
    foldlM_applyUpgradeConsolidation_validators epoch0 transfers
  obtain ⟨out, steps⟩ := steps
  have dAt : ∀ j, drainedAt pre j = (drainedFold creds (appliedTransfers pre)).any (·.toNat == j) :=
    fun j => by simp [drainedAt, credsOk]
  obtain ⟨regs2, size2, kept2⟩ := (raiseThresholds_invariant good (KeptFrom first)
    (fun _ _ _ _ _ _ held read set written => held.write read set written)
    ⟨rfl, rfl, fun _ => rfl⟩ steps).1
  refine ⟨regs2.trans (regs1.trans regs0), size2.trans (size1.trans size0), fun j => ?_,
    fun j named => ?_, fun j unnamed => ?_⟩
  · have pubkeys := congrArg (Option.map Prod.fst) (kept2 j)
    have pubkeys0 := congrArg (Option.map Prod.fst) (kept0 j)
    simp only [Option.map_map] at pubkeys pubkeys0
    exact pubkeys.trans ((keys1 j).trans pubkeys0)
  · obtain ⟨v, read, exit, withdrawable⟩ := moved1 j (by rw [← dAt]; exact named)
    have same := kept2 j
    rw [read] at same
    cases found : merged.validators.data[j]? with
    | none => simp [found] at same
    | some w =>
      simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
      exact ⟨w, rfl, same.2.1.trans exit, same.2.2.1.trans withdrawable⟩
  · rw [kept2 j, kept1 j (by rw [← dAt]; exact unnamed), kept0 j]

/-- Two states with the same registrations and keys keep the same self-registrations. -/
private theorem upgradeValidatorRegistrations_congr {a b : BeaconState preset .hegota}
    (regs : b.validatorPqRegistrations = a.validatorPqRegistrations)
    (keys : ∀ j : Nat, (b.validators.data[j]?).map Validator.pubkey =
      (a.validators.data[j]?).map Validator.pubkey) :
    upgradeValidatorRegistrations b = upgradeValidatorRegistrations a := by
  have legacy : (b.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes) =
      a.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes := by
    apply Array.ext_getElem?
    intro j
    simp only [Array.getElem?_map]
    have derived := congrArg
      (Option.map fun k : Cryptography.Bls.BLSPubkey => computeLegacyXmssPubkey k.bytes) (keys j)
    simp only [Option.map_map] at derived
    exact derived
  rw [upgradeValidatorRegistrations_eq_filter, upgradeValidatorRegistrations_eq_filter, legacy,
    regs]

/-- The registration pass keeps the registered indices: it keeps the registrations and the keys. -/
private theorem pqRegisteredIndices_eq_of_merge {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    pqRegisteredIndices merged = pqRegisteredIndices pre := by
  obtain ⟨regs, -, keys, -⟩ := mergeConsolidationRegistrations_validators ok
  unfold pqRegisteredIndices
  rw [upgradeValidatorRegistrations_congr regs keys]

/-! ## The upgrade -/

/-- A successful upgrade to PQ gives each validator `exitAfter` and `withdrawableAfter`.

Both read the epoch of the Heze state `pre` and the validator's record there.

`ok` assumes success, and `inRange` that index `i` is in the registry. -/
theorem upgradeToPq_epochs {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    (inRange : i < pre.validators.data.size) :
    ∃ w, post.validators.data[i]? = some w ∧
      w.exitEpoch.toNat = exitAfter (getCurrentEpoch pre).toNat
        pre.validators.data[i].exitEpoch.toNat (registeredAt pre i) (movedAt pre i) ∧
      w.withdrawableEpoch.toNat = withdrawableAfter (getCurrentEpoch pre).toNat
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
        pre.validators.data[i].withdrawableEpoch.toNat pre.validators.data[i].slashed
        (registeredAt pre i) (movedAt pre i) := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok merge
  obtain ⟨-, size, -, moved, stays⟩ := mergeConsolidationRegistrations_validators merge
  have epoch : getCurrentEpoch merged = getCurrentEpoch pre :=
    mergeConsolidationRegistrations_epoch (pre := removeUnfinalizedRegistrations pre) merge
  have registered : (pqRegisteredIndices merged).contains i = registeredAt pre i := by
    rw [registeredAt, pqRegisteredIndices_eq_of_merge merge]
  -- The filter keeps the registry, so `merged` has the indices of `pre`.
  have hi : i < merged.validators.data.size := size ▸ inRange
  obtain ⟨outSize, each⟩ := computeValidators_spec computed
  have ho : i < post.validators.data.size := outSize ▸ hi
  obtain ⟨w, step, out⟩ := each i hi ho
  rw [epoch, registered] at step
  obtain ⟨slashed, exit, withdrawable⟩ := upgradePqValidator_epochs step
  refine ⟨_, Array.getElem?_eq_getElem ho, ?_, ?_⟩ <;>
    simp only [out, upgradeSweepThreshold_exitEpoch, upgradeSweepThreshold_withdrawableEpoch,
      upgradePqKeys_exitEpoch, upgradePqKeys_withdrawableEpoch, exit, withdrawable]
  all_goals
    cases m : movedAt pre i
    · have same := stays i m
      simp only [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem inRange, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨-, e, d, s⟩ := same
      simp [exitAfter, withdrawableAfter, e, d, s]
    · obtain ⟨v, read, e, d⟩ := moved i m
      rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at read
      subst read
      -- The filter keeps the slot, so the epoch.
      change _ = getCurrentEpoch pre at e d
      cases registeredAt pre i <;> cases merged.validators.data[i].slashed <;>
        simp [exitAfter, withdrawableAfter, e, d]

/-- Moved: a drained source leaves the upgrade with both epochs at the upgrade epoch (b2ac52cef).

It needs no premise on owners, activation or slashing, and the source is in the registry.

A source that keeps a remainder is not moved: `upgradeToPq_epochs` gives its epochs. -/
theorem upgradeToPq_epochs_of_moved {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {source : ValidatorIndex} (moved : movedAt pre source.toNat = true) :
    ∃ w, post.validators.data[source.toNat]? = some w ∧
      w.exitEpoch = getCurrentEpoch pre ∧ w.withdrawableEpoch = getCurrentEpoch pre := by
  -- The transfer read the source's record, so the source is in the registry.
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨-, size, -, written, -⟩ := mergeConsolidationRegistrations_validators merge
  obtain ⟨v, read, -⟩ := written _ moved
  have inRange : source.toNat < pre.validators.data.size :=
    size ▸ (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨w, found, exit, withdrawable⟩ := upgradeToPq_epochs ok inRange
  simp only [moved, exitAfter, withdrawableAfter, ↓reduceIte] at exit withdrawable
  exact ⟨w, found, UInt64.toNat_inj.mp exit, UInt64.toNat_inj.mp withdrawable⟩

/-- Unregistered: a validator that is not an applied source exits at `min(old, F)`.

It is withdrawable at its old epoch if slashed, and else at `min(old, F + delay)`. -/
theorem upgradeToPq_epochs_of_unregistered {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    (inRange : i < pre.validators.data.size) (unregistered : registeredAt pre i = false)
    (unmoved : movedAt pre i = false) :
    ∃ w, post.validators.data[i]? = some w ∧
      w.exitEpoch.toNat =
        min pre.validators.data[i].exitEpoch.toNat (getCurrentEpoch pre).toNat ∧
      w.withdrawableEpoch.toNat =
        if pre.validators.data[i].slashed then pre.validators.data[i].withdrawableEpoch.toNat
        else min pre.validators.data[i].withdrawableEpoch.toNat
          ((getCurrentEpoch pre).toNat +
            config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  obtain ⟨w, found, exit, withdrawable⟩ := upgradeToPq_epochs ok inRange
  rw [unregistered, unmoved] at exit withdrawable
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

/-- Stale source: with distinct owners, a stored consolidation entry that is not applied.

It was not selected, or from ad64fb622 its pair was skipped at the cap.

Its validator is neither registered nor moved, so it exits and is withdrawable as stale.

`inRange` assumes that the entry names a validator of the registry. -/
theorem upgradeToPq_epochs_of_stale {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (owners : OwnersDistinct pre (by decide)) {r : ValidatorPQRegistration}
    (stored : r ∈ (pre.validatorPqRegistrations (by decide)).data)
    (entry : r.targetIndex ≠ r.validatorIndex)
    (unselected : ∀ p ∈ appliedConsolidations (removeUnfinalizedRegistrations pre),
      p.1 ≠ r.validatorIndex)
    (inRange : r.validatorIndex.toNat < pre.validators.data.size) :
    ∃ w, post.validators.data[r.validatorIndex.toNat]? = some w ∧
      w.exitEpoch.toNat = min pre.validators.data[r.validatorIndex.toNat].exitEpoch.toNat
        (getCurrentEpoch pre).toNat ∧
      w.withdrawableEpoch.toNat =
        if pre.validators.data[r.validatorIndex.toNat].slashed then
          pre.validators.data[r.validatorIndex.toNat].withdrawableEpoch.toNat
        else min pre.validators.data[r.validatorIndex.toNat].withdrawableEpoch.toNat
          ((getCurrentEpoch pre).toNat +
            config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  refine upgradeToPq_epochs_of_unregistered ok inRange ?_ ?_
  · cases registered : registeredAt pre r.validatorIndex.toNat
    · rfl
    obtain ⟨t, tIn, self, named⟩ := exists_of_registeredAt registered
    rw [eq_of_owner owners stored tIn named.symm] at entry
    exact absurd self entry
  · cases moved : movedAt pre r.validatorIndex.toNat
    · rfl
    obtain ⟨p, member, named⟩ := movedAt_source moved
    exact absurd (UInt64.toNat_inj.mp named) (unselected p member)

/-- Self: with distinct owners, a validator with a surviving self-registration keeps its epochs.

The upgrade read that validator, so it is in the registry. -/
theorem upgradeToPq_epochs_of_registered {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (owners : OwnersDistinct pre (by decide)) {i : Nat}
    (registered : registeredAt pre i = true) :
    ∃ v w, pre.validators.data[i]? = some v ∧ post.validators.data[i]? = some w ∧
      w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
  have inRange := lt_size_of_registeredAt ok registered
  -- A selected source holds a consolidation entry, its only entry.
  have unmoved : movedAt pre i = false := by
    cases moved : movedAt pre i
    · rfl
    obtain ⟨⟨source, target⟩, member, named⟩ := movedAt_source moved
    obtain ⟨apart, r, rIn, -, rSource, rTarget, -⟩ :=
      (mem_getConsolidationTargets_removeUnfinalizedRegistrations_iff owners).mp
        ((appliedConsolidations_sublist _).subset member)
    obtain ⟨t, tIn, self, tNamed⟩ := exists_of_registeredAt registered
    have sourceNamed : source.toNat = i := named
    have same := eq_of_owner owners rIn tIn (by rw [rSource, tNamed, sourceNamed])
    subst same
    exact absurd (rSource.symm.trans (self.symm.trans rTarget)) apart
  obtain ⟨w, found, exit, withdrawable⟩ := upgradeToPq_epochs ok inRange
  simp only [registered, unmoved, exitAfter, withdrawableAfter, Bool.true_or, Bool.false_eq_true,
    ↓reduceIte] at exit withdrawable
  exact ⟨_, w, Array.getElem?_eq_getElem inRange, found, UInt64.toNat_inj.mp exit,
    UInt64.toNat_inj.mp withdrawable⟩

/-! ## A source that keeps a remainder (b2ac52cef)

A drained source exits at the upgrade epoch `F` (`upgradeToPq_epochs_of_moved`).

A source that keeps a remainder keeps its epochs through the merge.

Without a surviving self-registration, `compute_validators` then exits it at `min(old, F)`.

That gives a finite exit. The exact epoch `F` needs its old exit to be after `F`.

A source with a surviving self-registration is kept registered, and nothing here covers it. -/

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
  cases moved : movedAt pre t.1.toNat
  · have inRange : t.1.toNat < pre.validators.data.size :=
      appliedTransfers_source_lt (pre := removeUnfinalizedRegistrations pre) applied
    obtain ⟨w, found, exit, -⟩ :=
      upgradeToPq_epochs_of_unregistered ok inRange unregistered moved
    have le : w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat := by
      rw [exit]
      exact Nat.min_le_right _ _
    exact ⟨w, found, le, finite w le⟩
  · obtain ⟨w, found, exit, -⟩ := upgradeToPq_epochs_of_moved ok moved
    have le : w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat := by rw [exit]; exact Nat.le_refl _
    exact ⟨w, found, le, finite w le⟩

/-- **With distinct owners, a source of the upgrade's pairs has no surviving self-registration.**

It owns its consolidation entry, so it owns no self-registration. -/
theorem registeredAt_eq_false_of_source {pre : BeaconState preset .hegota}
    (owners : OwnersDistinct pre (by decide)) {source target : ValidatorIndex}
    (selected : (source, target) ∈ getConsolidationTargets (removeUnfinalizedRegistrations pre)) :
    registeredAt pre source.toNat = false := by
  rw [Bool.eq_false_iff]
  intro registered
  obtain ⟨r, rIn, entry, rSource, -⟩ := getConsolidationTargets_mem rfl _ selected
  obtain ⟨t, tIn, named⟩ := mem_of_registeredAt registered
  rw [upgradeValidatorRegistrations_eq_filter, Array.mem_filter] at tIn
  obtain ⟨stored, keep⟩ := tIn
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at keep
  have same : r = t := List.inj_on_of_nodup_map
    (ownersDistinct_removeUnfinalizedRegistrations owners) (Array.mem_toList_iff.mpr rIn)
    (Array.mem_toList_iff.mpr stored) (rSource.trans (UInt64.toNat_inj.mp named).symm)
  subst same
  rw [entry] at keep
  exact Bool.noConfusion keep.1

end EthLib.Consensus.MassConsolidation.Ranked
