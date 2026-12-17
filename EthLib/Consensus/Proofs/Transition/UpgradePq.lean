module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.UpgradeAttestingSets
import Std.Data.TreeSet.Lemmas
import Std.Data.TreeMap.Lemmas

/-!
# Validators at the Heze to PQ boundary

The registry keeps its indices, credentials, effective balances and slashing flags.

Each validator takes the XMSS key and VRF root that `compute_validators` assigns.

At spec ff6b25d3e a registered validator is unchanged and an unregistered one exits.

There the builders, their payments and withdrawals follow `computeBuilders` and its two companions.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

theorem nonLegacyRegistrations_eq_filter (pre : BeaconState preset .hegota) :
    nonLegacyRegistrations pre =
      (pre.validatorPqRegistrations (by decide)).data.filter fun r =>
        !(pre.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
          (pqKey r.pqData) := by
  simp [nonLegacyRegistrations, Std.TreeSet.contains_ofList]

/-- The registrations that the upgrade keeps, as `get_validator_pq_registrations` scans them.

They are the self-registrations whose key is the derived key of no validator (spec 50179bbb9). -/
theorem upgradeValidatorRegistrations_eq_filter (pre : BeaconState preset .hegota) :
    upgradeValidatorRegistrations pre =
      (pre.validatorPqRegistrations (by decide)).data.filter fun r =>
        !isConsolidationEntry r &&
          !(pre.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
            (pqKey r.pqData) := by
  simp [upgradeValidatorRegistrations, nonLegacyRegistrations, Std.TreeSet.contains_ofList,
    Array.filter_filter]

/-- A selected pair comes from a surviving registration or from the unfiltered queue. -/
theorem getConsolidationTargets_mem {pre : BeaconState preset .hegota}
    {pairs : List (ValidatorIndex × ValidatorIndex)} (ok : getConsolidationTargets pre = pairs) :
    ∀ p ∈ pairs,
      (∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        isConsolidationEntry r = true ∧ r.validatorIndex = p.1 ∧ r.targetIndex = p.2 ∧
        ∃ t ∈ upgradeValidatorRegistrations pre, t.validatorIndex = p.2) ∨
      ∃ q ∈ (pre.pendingConsolidations (by decide)).data,
        q.sourceIndex = p.1 ∧ q.targetIndex = p.2 := by
  subst pairs
  intro p member
  unfold getConsolidationTargets consolidationPairs at member
  rcases List.mem_append.mp member with registered | queued
  · obtain ⟨r, selected, rfl⟩ := List.mem_map.mp registered
    obtain ⟨kept, test⟩ := List.mem_filter.mp selected
    obtain ⟨entry, named⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨t, tIn, target⟩ := Array.any_eq_true'.mp named
    exact .inl ⟨r, (Array.mem_filter.mp (Array.mem_toList_iff.mp kept)).1, entry,
      rfl, rfl, t, tIn, by simpa using target⟩
  · obtain ⟨q, qIn, rfl⟩ := List.mem_map.mp queued
    exact .inr ⟨q, Array.mem_toList_iff.mp qIn, rfl, rfl⟩

private theorem foldl_insertIfNew_getElem? (key : Cryptography.Bls.BLSPubkey) :
    ∀ (validators : List Validator) (start : Nat)
      (positions : Std.TreeMap Cryptography.Bls.BLSPubkey Nat),
      ((validators.zipIdx start).foldl (fun positions (v, i) => positions.insertIfNew v.pubkey i)
          positions)[key]? =
        positions[key]?.or ((validators.findIdx? (·.pubkey == key)).map (· + start))
  | [], _, _ => by simp
  | v :: rest, start, positions => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_insertIfNew_getElem? key rest (start + 1),
      Std.TreeMap.getElem?_insertIfNew, List.findIdx?_cons]
    by_cases same : v.pubkey = key
    · subst same
      by_cases held : v.pubkey ∈ positions
      · obtain ⟨p, found⟩ := Option.isSome_iff_exists.mp
          (Std.TreeMap.isSome_getElem?_iff_mem.mpr held)
        simp [held]
      · simp [held]
    · have other : compare v.pubkey key ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
      simp only [other, false_and, ↓reduceIte, beq_iff_eq, same, Option.map_map]
      congr 2
      funext i
      simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1 start]

/-- The first position of a key is the first index whose validator holds it. -/
theorem firstKeyPositions_getElem? (validators : Array Validator)
    (key : Cryptography.Bls.BLSPubkey) :
    (firstKeyPositions validators)[key]? =
      (validators.findFinIdx? (·.pubkey == key)).map (·.val) := by
  rw [firstKeyPositions, ← Array.foldl_toList, Array.toList_zipIdx,
    foldl_insertIfNew_getElem? key validators.toList 0, ← Array.findIdx?_eq_map_findFinIdx?_val]
  rcases validators with ⟨validators⟩
  simp

/-- The pending deposits after the upgrade, as `compute_pending_deposits` finds each validator.

It is the first index whose validator holds the key of the deposit.

A deposit for no validator stays if it names a legacy key, and goes otherwise. -/
theorem computePendingDepositsWith_eq_scan (data : Std.TreeMap Nat (Vector UInt8 72))
    (pre : BeaconState preset .hegota) :
    computePendingDepositsWith data pre =
      (pre.pendingDeposits (by decide)).data.filterMap fun deposit =>
        match pre.validators.data.findFinIdx? (·.pubkey == deposit.pubkey) with
        | some index =>
          some { deposit with pubkey :=
              (upgradePqKeys data[index.val]? pre.validators.data[index]).pubkey }
        | none => if isLegacyPubkey deposit.pubkey.bytes then some deposit else none := by
  unfold computePendingDepositsWith
  refine Array.filterMap_congr rfl (funext fun deposit => ?_) rfl rfl
  rw [firstKeyPositions_getElem?]
  cases pre.validators.data.findFinIdx? (·.pubkey == deposit.pubkey) with
  | none => rfl
  | some index => simp

/-- Whether the upgrade to PQ keeps a pending deposit of the Heze state.

It keeps a deposit for a validator of the state, and a deposit that names a legacy key. -/
def keptAtPqUpgrade (pre : BeaconState preset .hegota) (deposit : PendingDeposit) : Bool :=
  pre.validators.data.any (·.pubkey == deposit.pubkey) || isLegacyPubkey deposit.pubkey.bytes

/-- The upgrade keeps, in order, the deposits that `keptAtPqUpgrade` selects.

Each keeps its credentials, amount, signature and slot; only its key may change. -/
theorem computePendingDepositsWith_kept (data : Std.TreeMap Nat (Vector UInt8 72))
    (pre : BeaconState preset .hegota) :
    (computePendingDepositsWith data pre).toList.map
        (fun d => (d.withdrawalCredentials, d.amount, d.signature, d.slot)) =
      ((pre.pendingDeposits (by decide)).data.toList.filter (keptAtPqUpgrade pre)).map
        (fun d => (d.withdrawalCredentials, d.amount, d.signature, d.slot)) := by
  rw [computePendingDepositsWith_eq_scan, Array.toList_filterMap]
  induction (pre.pendingDeposits (by decide)).data.toList with
  | nil => rfl
  | cons deposit rest ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases found : pre.validators.data.findFinIdx? (·.pubkey == deposit.pubkey) with
    | some index =>
      have kept : keptAtPqUpgrade pre deposit = true := by
        have holds := (Array.findFinIdx?_eq_some_iff.mp found).1
        simp only [keptAtPqUpgrade, Bool.or_eq_true, Array.any_eq_true]
        exact .inl ⟨index.val, index.isLt, holds⟩
      simp only [kept, ↓reduceIte, List.map_cons, ih]
    | none =>
      have absent : pre.validators.data.any (·.pubkey == deposit.pubkey) = false := by
        rw [Array.any_eq_false]
        intro i inside
        exact Array.findFinIdx?_eq_none_iff.mp found _ (Array.getElem_mem inside)
      cases legacy : isLegacyPubkey deposit.pubkey.bytes <;>
        simp only [keptAtPqUpgrade, absent, legacy, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, ih]

/-- The dictionary of `compute_validators` holds, at each index, the data of its last registration.
-/
theorem upgradePqDataMap_getElem? (pre : BeaconState preset .hegota) (index : Nat) :
    (upgradePqDataMap pre)[index]? = upgradePqData pre index := by
  unfold upgradePqDataMap upgradePqData
  rw [Array.findRev?_eq_find?_reverse, ← Array.find?_toList, Array.toList_reverse]
  -- Each insertion overwrites the data of its index, so the last registration of it is read.
  suffices step : ∀ (l : List ValidatorPQRegistration) (m : Std.TreeMap Nat (Vector UInt8 72)),
      (l.foldl (fun data r => data.insert r.validatorIndex.toNat r.pqData) m)[index]? =
        ((l.reverse.find? (·.validatorIndex.toNat == index)).map (·.pqData)).or m[index]? by
    simpa [← Array.foldl_toList] using step (upgradeValidatorRegistrations pre).toList {}
  intro l
  induction l with
  | nil => intro m; simp
  | cons r rest ih =>
    intro m
    rw [List.foldl_cons, ih, List.reverse_cons, List.find?_append]
    by_cases hit : r.validatorIndex.toNat = index
    · cases found : rest.reverse.find? (·.validatorIndex.toNat == index) <;> simp [hit]
    · cases found : rest.reverse.find? (·.validatorIndex.toNat == index) <;>
        simp [Std.TreeMap.getElem?_insert, hit]

/-- An index is registered exactly when the dictionary of `compute_validators` holds data for it.
-/
theorem upgradePqDataMap_contains (pre : BeaconState preset .hegota) (index : Nat) :
    (upgradePqDataMap pre).contains index = (pqRegisteredIndices pre).contains index := by
  unfold upgradePqDataMap pqRegisteredIndices
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  -- Both folds insert the same indices, so they agree on every index from equal starts.
  suffices step : ∀ (l : List ValidatorPQRegistration) (m : Std.TreeMap Nat (Vector UInt8 72))
      (s : Std.TreeSet Nat), (∀ k, m.contains k = s.contains k) →
      (l.foldl (fun data r => data.insert r.validatorIndex.toNat r.pqData) m).contains index =
        (l.foldl (fun keys r => keys.insert r.validatorIndex.toNat) s).contains index by
    exact step _ {} {} fun k => by simp
  intro l
  induction l with
  | nil => intro m s same; exact same index
  | cons r rest ih =>
    intro m s same
    refine ih _ _ fun k => ?_
    by_cases hit : r.validatorIndex.toNat = k
    · simp [Std.TreeMap.contains_insert, Std.TreeSet.contains_insert, hit]
    · simp [Std.TreeMap.contains_insert, Std.TreeSet.contains_insert, same k]

/-- Each index of the old registry maps to the validator assigned that index's role.

It holds the keys that `compute_validators` gives it, and its sweep threshold from the map. -/
theorem computeValidators_spec {pre : BeaconState preset .hegota} {out : Array Validator}
    {sweepThresholds : Std.TreeMap Nat Gwei}
    (ok : computeValidators delay pre sweepThresholds = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (i : Nat) (hi : i < pre.validators.data.size) (ho : i < out.size), ∃ w,
        upgradePqValidator (getCurrentEpoch pre) delay
          ((pqRegisteredIndices pre).contains i)
          pre.validators.data[i] = .ok w ∧
        out[i] = upgradeSweepThreshold preset sweepThresholds i
          (upgradePqKeys (upgradePqData pre i) w) := by
  unfold computeValidators computeValidatorsWith at ok
  obtain ⟨len, mapped⟩ := array_mapM_ok ok
  refine ⟨by simpa using len, fun i hi ho => ?_⟩
  have atIndex := mapped i (by simpa using hi) ho
  rw [Array.getElem_zipIdx] at atIndex
  simp only [Functor.map, Except.map] at atIndex
  split at atIndex
  · cases atIndex
  · rename_i w computed
    exact ⟨w, by simpa [upgradePqDataMap_contains] using computed,
      by simpa [upgradePqDataMap_getElem?] using (Except.ok.inj atIndex).symm⟩

/-- The sweep threshold is the only field that `upgradeSweepThreshold` writes. -/
@[simp] theorem upgradeSweepThreshold_pubkey (sweepThresholds : Std.TreeMap Nat Gwei) (i : Nat)
    (v : Validator) : (upgradeSweepThreshold preset sweepThresholds i v).pubkey = v.pubkey := by
  rfl

@[simp, inherit_doc upgradeSweepThreshold_pubkey]
theorem upgradeSweepThreshold_withdrawalCredentials (sweepThresholds : Std.TreeMap Nat Gwei)
    (i : Nat) (v : Validator) :
    (upgradeSweepThreshold preset sweepThresholds i v).withdrawalCredentials =
      v.withdrawalCredentials := by
  rfl

@[simp, inherit_doc upgradeSweepThreshold_pubkey]
theorem upgradeSweepThreshold_effectiveBalance (sweepThresholds : Std.TreeMap Nat Gwei)
    (i : Nat) (v : Validator) :
    (upgradeSweepThreshold preset sweepThresholds i v).effectiveBalance = v.effectiveBalance := by
  rfl

@[simp, inherit_doc upgradeSweepThreshold_pubkey]
theorem upgradeSweepThreshold_slashed (sweepThresholds : Std.TreeMap Nat Gwei) (i : Nat)
    (v : Validator) : (upgradeSweepThreshold preset sweepThresholds i v).slashed = v.slashed := by
  rfl

@[simp, inherit_doc upgradeSweepThreshold_pubkey]
theorem upgradeSweepThreshold_activationEligibilityEpoch (sweepThresholds : Std.TreeMap Nat Gwei)
    (i : Nat) (v : Validator) :
    (upgradeSweepThreshold preset sweepThresholds i v).activationEligibilityEpoch =
      v.activationEligibilityEpoch := by
  rfl

@[simp, inherit_doc upgradeSweepThreshold_pubkey]
theorem upgradeSweepThreshold_activationEpoch (sweepThresholds : Std.TreeMap Nat Gwei) (i : Nat)
    (v : Validator) :
    (upgradeSweepThreshold preset sweepThresholds i v).activationEpoch = v.activationEpoch := by
  rfl

@[simp, inherit_doc upgradeSweepThreshold_pubkey]
theorem upgradeSweepThreshold_exitEpoch (sweepThresholds : Std.TreeMap Nat Gwei) (i : Nat)
    (v : Validator) :
    (upgradeSweepThreshold preset sweepThresholds i v).exitEpoch = v.exitEpoch := by
  rfl

@[simp, inherit_doc upgradeSweepThreshold_pubkey]
theorem upgradeSweepThreshold_withdrawableEpoch (sweepThresholds : Std.TreeMap Nat Gwei)
    (i : Nat) (v : Validator) :
    (upgradeSweepThreshold preset sweepThresholds i v).withdrawableEpoch =
      v.withdrawableEpoch := by
  rfl

@[simp, inherit_doc upgradeSweepThreshold_pubkey]
theorem upgradeSweepThreshold_xmssPubkey (sweepThresholds : Std.TreeMap Nat Gwei) (i : Nat)
    (v : Validator) :
    (upgradeSweepThreshold preset sweepThresholds i v).xmssPubkey = v.xmssPubkey := by
  rfl

@[simp, inherit_doc upgradeSweepThreshold_pubkey]
theorem upgradeSweepThreshold_vrfRoot (sweepThresholds : Std.TreeMap Nat Gwei) (i : Nat)
    (v : Validator) : (upgradeSweepThreshold preset sweepThresholds i v).vrfRoot = v.vrfRoot := by
  rfl

/-- The sweep threshold after the upgrade is that of the map, by default the Electra maximum. -/
@[simp] theorem upgradeSweepThreshold_sweepThreshold (sweepThresholds : Std.TreeMap Nat Gwei)
    (i : Nat) (v : Validator) :
    (upgradeSweepThreshold preset sweepThresholds i v).sweepThreshold =
      sweepThresholds.getD i preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  rfl

/-- The keys are the only fields that `upgradePqKeys` writes. -/
@[simp] theorem upgradePqKeys_withdrawalCredentials (data : Option (Vector UInt8 72))
    (v : Validator) : (upgradePqKeys data v).withdrawalCredentials = v.withdrawalCredentials := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_effectiveBalance (data : Option (Vector UInt8 72)) (v : Validator) :
    (upgradePqKeys data v).effectiveBalance = v.effectiveBalance := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_slashed (data : Option (Vector UInt8 72)) (v : Validator) :
    (upgradePqKeys data v).slashed = v.slashed := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_activationEligibilityEpoch (data : Option (Vector UInt8 72))
    (v : Validator) :
    (upgradePqKeys data v).activationEligibilityEpoch = v.activationEligibilityEpoch := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_activationEpoch (data : Option (Vector UInt8 72)) (v : Validator) :
    (upgradePqKeys data v).activationEpoch = v.activationEpoch := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_exitEpoch (data : Option (Vector UInt8 72)) (v : Validator) :
    (upgradePqKeys data v).exitEpoch = v.exitEpoch := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_withdrawableEpoch (data : Option (Vector UInt8 72)) (v : Validator) :
    (upgradePqKeys data v).withdrawableEpoch = v.withdrawableEpoch := by
  rfl

/-- The 48-byte key field after the upgrade is the request form of the XMSS key. -/
@[simp] theorem upgradePqKeys_pubkey (data : Option (Vector UInt8 72)) (v : Validator) :
    (upgradePqKeys data v).pubkey = requestPubkey (upgradePqKeys data v).xmssPubkey := by
  rfl

/-- Only exit and withdrawable epochs can change.

`compute_validators` at spec ff6b25d3e assigns them.

A registered validator is unchanged.

An unregistered one exits at the upgrade epoch at the latest.

It is withdrawable `delay` epochs after the upgrade epoch at the latest, unless slashed.

Nothing activates. -/
theorem upgradePqValidator_eq {v w : Validator} {epoch delay : Epoch} {registered : Bool}
    (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w = if registered then v
      else { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch :=
        (if v.slashed then v.withdrawableEpoch
          else min v.withdrawableEpoch (epoch + delay)) } := by
  cases registered
  · simp only [upgradePqValidator, Bool.false_eq_true, ite_false, pure, Except.pure] at ok ⊢
    cases h : v.slashed <;> by_cases fit : epoch.toNat + delay.toNat < 2 ^ 64 <;>
      simp [h, liftAccessor, liftArith, addChecked, fit, Except.mapError, bind, Except.bind]
        at ok ⊢ <;> exact ok.symm
  · simp only [upgradePqValidator, ite_true, pure, Except.pure, Except.ok.injEq] at ok ⊢
    exact ok.symm

/-- The upgrade keeps every validator's activation epoch. -/
theorem upgradePqValidator_activationEpoch {v w : Validator} {epoch delay : Epoch}
    {registered : Bool} (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w.activationEpoch = v.activationEpoch := by
  rw [upgradePqValidator_eq ok]
  split <;> rfl

/-- At every old index the three fields outside the keys and the epoch assignments remain equal.

The keys change: the record takes the XMSS key and VRF root that `compute_validators` assigns. -/
theorem computeValidators_kept {pre : BeaconState preset .hegota} {out : Array Validator}
    {sweepThresholds : Std.TreeMap Nat Gwei}
    (ok : computeValidators delay pre sweepThresholds = .ok out) (i : Nat)
    (hi : i < pre.validators.data.size) (ho : i < out.size) :
    let v := pre.validators.data[i]
    let w := out[i]
    w.withdrawalCredentials = v.withdrawalCredentials ∧
      w.effectiveBalance = v.effectiveBalance ∧ w.slashed = v.slashed := by
  dsimp only
  obtain ⟨w, computed, eq⟩ := (computeValidators_spec ok).2 i hi ho
  rw [eq, upgradePqValidator_eq computed]
  split <;> simp

/-- At every old index, the threshold after the upgrade is that of the map.

An index absent from the map takes `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem computeValidators_sweepThreshold_eq {pre : BeaconState preset .hegota}
    {out : Array Validator} {sweepThresholds : Std.TreeMap Nat Gwei}
    (ok : computeValidators delay pre sweepThresholds = .ok out) (i : Nat)
    (hi : i < pre.validators.data.size) (ho : i < out.size) :
    out[i].sweepThreshold = sweepThresholds.getD i preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  obtain ⟨w, -, eq⟩ := (computeValidators_spec ok).2 i hi ho
  rw [eq, upgradeSweepThreshold_sweepThreshold]

/-- At every old index, the validator after the upgrade is the one `upgradePqValidator_eq` gives.

It holds the keys that `compute_validators` assigns, and its sweep threshold from the map. -/
theorem computeValidators_eq {pre : BeaconState preset .hegota} {out : Array Validator}
    {sweepThresholds : Std.TreeMap Nat Gwei}
    (ok : computeValidators delay pre sweepThresholds = .ok out) (i : Nat)
    (hi : i < pre.validators.data.size) (ho : i < out.size) :
    let v := pre.validators.data[i]
    let epoch := getCurrentEpoch pre
    out[i] = upgradeSweepThreshold preset sweepThresholds i (upgradePqKeys (upgradePqData pre i)
      (if (pqRegisteredIndices pre).contains i then v
        else { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch :=
          (if v.slashed then v.withdrawableEpoch
          else min v.withdrawableEpoch (epoch + delay)) })) :=
  by
  obtain ⟨w, computed, eq⟩ := (computeValidators_spec ok).2 i hi ho
  rw [eq, upgradePqValidator_eq computed]

/-- Placing the keys commutes with the epoch assignment, which reads no key. -/
theorem upgradePqValidator_upgradePqKeys {epoch delay : Epoch} {registered : Bool}
    {v w : Validator} (data : Option (Vector UInt8 72))
    (ok : upgradePqValidator epoch delay registered v = .ok w) :
    upgradePqValidator epoch delay registered (upgradePqKeys data v) =
      .ok (upgradePqKeys data w) := by
  rw [upgradePqValidator_eq ok]
  cases registered
  · simp only [upgradePqValidator, Bool.false_eq_true, ite_false, pure, Except.pure] at ok ⊢
    cases h : v.slashed <;> by_cases fit : epoch.toNat + delay.toNat < 2 ^ 64 <;>
      simp [h, liftAccessor, liftArith, addChecked, fit, Except.mapError, bind, Except.bind,
        upgradePqKeys] at ok ⊢
  · rfl

/-- Placing the sweep threshold commutes with the epoch assignment, which reads no threshold. -/
theorem upgradePqValidator_upgradeSweepThreshold {epoch delay : Epoch} {registered : Bool}
    {v w : Validator} (sweepThresholds : Std.TreeMap Nat Gwei) (i : Nat)
    (ok : upgradePqValidator epoch delay registered v = .ok w) :
    upgradePqValidator epoch delay registered
      (upgradeSweepThreshold preset sweepThresholds i v) =
      .ok (upgradeSweepThreshold preset sweepThresholds i w) := by
  rw [upgradePqValidator_eq ok]
  cases registered
  · simp only [upgradePqValidator, Bool.false_eq_true, ite_false, pure, Except.pure] at ok ⊢
    cases h : v.slashed <;> by_cases fit : epoch.toNat + delay.toNat < 2 ^ 64 <;>
      simp [h, liftAccessor, liftArith, addChecked, fit, Except.mapError, bind, Except.bind,
        upgradeSweepThreshold] at ok ⊢
  · rfl

/-- At every old index, the validator after the upgrade is the epoch assignment of the old one.

Its keys and its sweep threshold are placed. -/
theorem computeValidators_step {pre : BeaconState preset .hegota} {out : Array Validator}
    {sweepThresholds : Std.TreeMap Nat Gwei}
    (ok : computeValidators delay pre sweepThresholds = .ok out) (i : Nat)
    (hi : i < pre.validators.data.size) (ho : i < out.size) :
    upgradePqValidator (getCurrentEpoch pre) delay ((pqRegisteredIndices pre).contains i)
      (upgradeSweepThreshold preset sweepThresholds i
        (upgradePqKeys (upgradePqData pre i) pre.validators.data[i])) = .ok out[i] := by
  obtain ⟨w, computed, eq⟩ := (computeValidators_spec ok).2 i hi ho
  rw [eq]
  exact upgradePqValidator_upgradeSweepThreshold _ _
    (upgradePqValidator_upgradePqKeys _ computed)

/-- A builder is registered exactly when `compute_builders` finds PQ data for its key. -/
theorem isRegisteredBuilder_eq_isSome (pre : BeaconState preset .hegota) (builder : Builder) :
    isRegisteredBuilder pre builder = (upgradeBuilderPqData pre builder.pubkey).isSome := by
  simp only [isRegisteredBuilder, upgradeBuilderPqData, Array.findRev?_eq_find?_reverse,
    Option.isSome_map, Array.isSome_find?, Array.any_reverse]

/-- Writing the upgrade's attesting set of an epoch changes only the attesting sets. -/
theorem writeUpgradeAttestingSet_frame {config : Config} {p q : BeaconState preset .pq}
    {epoch : Epoch} (ok : writeUpgradeAttestingSet config p epoch = .ok q) :
    q = { p with attestingSets := q.attestingSets } := by
  unfold writeUpgradeAttestingSet at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, rfl⟩ := ok
  rfl

private theorem foldlM_writeUpgradeAttestingSet_frame {config : Config} :
    ∀ {epochs : List Epoch} {p q : BeaconState preset .pq},
      epochs.foldlM (writeUpgradeAttestingSet config) p = .ok q →
        q = { p with attestingSets := q.attestingSets }
  | [], p, q, ok => by cases ok; rfl
  | epoch :: rest, p, q, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨m, written, folded⟩ := bind_ok_iff.mp ok
    have later := foldlM_writeUpgradeAttestingSet_frame folded
    have first := writeUpgradeAttestingSet_frame written
    rw [later, first]

/-- The upgrade's attesting sets change only the attesting sets of the state. -/
theorem upgradeAttestingSets_frame {config : Config} {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q) :
    q = { p with attestingSets := q.attestingSets } := by
  rw [upgradeAttestingSets_eq (upgradeAttestingSets_next ok)] at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, folded⟩ := bind_ok_iff.mp ok
  -- The empty set of the epoch before the upgrade (spec 48c8fb1c7) writes only the ring.
  have first : middle = { p with attestingSets := middle.attestingSets } := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · obtain ⟨_, -, middleOk⟩ := bind_ok_iff.mp middleOk
      cases middleOk
      rfl
    · cases middleOk
      rfl
  rw [foldlM_writeUpgradeAttestingSet_frame folded, first]

/-- The steps of the upgrade of a merged Heze state up to the proposer lookahead.

It gives the validators of `computeValidators`, and keeps the balances, the slot and the header.

It gives the builders of `computeBuilders`, with the payments and withdrawals of spec ff6b25d3e.

It carries the latest bid to the PQ type, and draws the lookahead on the upgraded state. -/
theorem upgradeToPqMergedLookahead_steps {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    (ok : upgradeToPqMergedLookahead config sweepThresholds pre = .ok post) :
    ∃ payments withdrawals,
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre sweepThresholds =
        .ok post.validators.data ∧
      computeBuilderPendingPayments pre = .ok payments ∧
      computeBuilderPendingWithdrawals pre = .ok withdrawals ∧
      post.balances.data = pre.balances.data ∧
      post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      post.builders (by decide) = computeBuilders pre ∧
      post.builderPendingPayments (by decide) = payments ∧
      post.builderPendingWithdrawals (by decide) = withdrawals ∧
      post.latestExecutionPayloadBid (by decide) =
        { pre.latestExecutionPayloadBid (by decide) with
          blobKzgCommitments :=
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .pq } ∧
      initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  unfold upgradeToPqMergedLookahead at ok
  obtain ⟨validators, computed, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, paymentsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, withdrawalsOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  obtain ⟨committees, committeeOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at committeeOk
  subst committees
  obtain ⟨earliest, earliestOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨churn, churnOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i lookahead drawn
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk drawn
  have frame := upgradeAttestingSets_frame setsOk
  refine ⟨payments, withdrawals, ?_, paymentsOk, withdrawalsOk, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    drawn⟩ <;> rw [frame] <;> first | exact computed | rfl

/-- A successful upgrade of a merged Heze state has the steps of its upgrade up to the lookahead.

They are those of `upgradeToPqMergedLookahead_steps`. -/
theorem upgradeToPqMerged_steps {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    ∃ payments withdrawals,
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre sweepThresholds =
        .ok post.validators.data ∧
      computeBuilderPendingPayments pre = .ok payments ∧
      computeBuilderPendingWithdrawals pre = .ok withdrawals ∧
      post.balances.data = pre.balances.data ∧
      post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      post.builders (by decide) = computeBuilders pre ∧
      post.builderPendingPayments (by decide) = payments ∧
      post.builderPendingWithdrawals (by decide) = withdrawals ∧
      post.latestExecutionPayloadBid (by decide) =
        { pre.latestExecutionPayloadBid (by decide) with
          blobKzgCommitments :=
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .pq } ∧
      initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  -- The redraw of the window keeps every field that these read.
  replace ok := upgradeToPqMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  have steps := upgradeToPqMergedLookahead_steps ok
  exact steps

/-- The upgrade of a merged Heze state keeps exit churn and resets consolidation churn. -/
theorem upgradeToPqMerged_queues {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      (post.pendingConsolidations (by decide)).data = #[] ∧
      computeActivationExitEpoch preset (getCurrentEpoch pre) =
        .ok (post.earliestConsolidationEpoch (by decide)) ∧
      getConsolidationChurnLimit config post = .ok (post.consolidationBalanceToConsume (by decide)) := by
  replace ok := upgradeToPqMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  unfold upgradeToPqMergedLookahead at ok
  obtain ⟨validators, computed, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, paymentsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, withdrawalsOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  obtain ⟨committees, committeeOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at committeeOk
  subst committees
  obtain ⟨earliest, earliestOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨churn, churnOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  have frame := upgradeAttestingSets_frame setsOk
  rw [liftAccessor, mapError_ok_iff] at churnOk earliestOk
  rw [liftArith, mapError_ok_iff] at earliestOk
  refine ⟨?_, ?_, ?_, ?_, churnOk⟩ <;> rw [frame] <;> first | exact earliestOk | rfl

/-- Take a successful upgrade of a merged Heze state.

It assigns the validators that `computeValidators` gives. -/
theorem upgradeToPqMerged_validators {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre sweepThresholds =
      .ok post.validators.data :=
  (upgradeToPqMerged_steps ok).choose_spec.choose_spec.1

/-- A successful upgrade of a merged Heze state carries the balances. -/
theorem upgradeToPqMerged_balances {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    post.balances.data = pre.balances.data :=
  (upgradeToPqMerged_steps ok).choose_spec.choose_spec.2.2.2.1

/-- Take a successful upgrade of a merged Heze state.

It keeps the slot and header.

It gives the builders of `computeBuilders`.

Their pending payments and withdrawals are those of spec ff6b25d3e.

It keeps the latest bid but for its blob commitments, whose list it carries to the PQ type. -/
theorem upgradeToPqMerged_builderFields {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      post.builders (by decide) = computeBuilders pre ∧
      computeBuilderPendingPayments pre = .ok (post.builderPendingPayments (by decide)) ∧
      computeBuilderPendingWithdrawals pre = .ok (post.builderPendingWithdrawals (by decide)) ∧
      post.latestExecutionPayloadBid (by decide) =
        { pre.latestExecutionPayloadBid (by decide) with
          blobKzgCommitments :=
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .pq } := by
  obtain ⟨_, _, -, payments, withdrawals, -, slot, header, builders, paid, withdrawn, bid, -⟩ :=
    upgradeToPqMerged_steps ok
  exact ⟨slot, header, builders, paid ▸ payments, withdrawn ▸ withdrawals, bid⟩

/-- At the upgrade to PQ, a validator keeps its slashed flag and effective balance.

Its exit and withdrawable epochs can only fall, and a new exit is at most the epoch. -/
theorem upgradePqValidator_bounds {v w : Validator} {epoch delay : Epoch}
    {registered : Bool}
    (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w.slashed = v.slashed ∧ w.effectiveBalance = v.effectiveBalance ∧
      w.withdrawableEpoch.toNat ≤ v.withdrawableEpoch.toNat ∧
      w.exitEpoch.toNat ≤ v.exitEpoch.toNat ∧
      (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch.toNat ≤ epoch.toNat) := by
  rw [upgradePqValidator_eq ok]
  have low (a b : Epoch) : (min a b).toNat ≤ a.toNat ∧ (min a b).toNat ≤ b.toNat := by
    simp only [UInt64.min_def]; split <;> simp_all [UInt64.le_iff_toNat_le]; omega
  split
  · exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, .inl rfl⟩
  refine ⟨rfl, rfl, ?_, (low _ _).1, .inr (low _ _).2⟩
  dsimp only
  split
  · exact Nat.le_refl _
  · exact (low _ _).1

/-- At the upgrade to PQ, each validator after it comes from the one at its index before it.

The two validators are related as `upgradePqValidator_bounds` states. -/
theorem upgradeToPqMerged_validator_bounds {config : Config}
    {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post)
    {i : Nat}
    {w : Validator} (found : post.validators.data[i]? = some w) :
    ∃ v, pre.validators.data[i]? = some v ∧ w.slashed = v.slashed ∧
      w.effectiveBalance = v.effectiveBalance ∧
      w.withdrawableEpoch.toNat ≤ v.withdrawableEpoch.toNat ∧
      w.exitEpoch.toNat ≤ v.exitEpoch.toNat ∧
      (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat) := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPqMerged_validators ok)
  obtain ⟨ho, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have hi : i < pre.validators.data.size := size ▸ ho
  obtain ⟨w, computed, eq⟩ := each i hi ho
  rw [eq]
  simpa using ⟨_, Array.getElem?_eq_getElem hi, upgradePqValidator_bounds computed⟩

/-- A successful upgrade of a merged Heze state draws its lookahead on the upgraded state.

The draw reads the registry, the mixes, the attesting sets and the slot, not the lookahead. -/
theorem upgradeToPqMerged_proposerLookahead {config : Config}
    {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) :=
  (upgradeToPqMerged_steps ok).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2

/-- A fold of insertions holds the inserted keys only, and no more of them than it inserts. -/
private theorem foldl_insert_spec {α : Type} (key : α → Nat) :
    ∀ (items : List α) (start : Std.TreeSet Nat),
      (∀ k, k ∈ items.foldl (fun (s : Std.TreeSet Nat) x => s.insert (key x)) start →
        k ∈ start ∨ ∃ x ∈ items, key x = k) ∧
      (items.foldl (fun (s : Std.TreeSet Nat) x => s.insert (key x)) start).size ≤
        start.size + items.length
  | [], start => ⟨fun _ member => .inl member, by simp⟩
  | x :: rest, start => by
    obtain ⟨members, size⟩ := foldl_insert_spec key rest (start.insert (key x))
    refine ⟨fun k member => ?_, ?_⟩
    · rcases members k member with old | ⟨y, inRest, rfl⟩
      · rcases Std.TreeSet.mem_insert.mp old with same | old
        · exact .inr ⟨x, List.mem_cons_self, Std.LawfulEqCmp.eq_of_compare same⟩
        · exact .inl old
      · exact .inr ⟨y, List.mem_cons_of_mem _ inRest, rfl⟩
    · have := Std.TreeSet.size_insert_le (t := start) (k := key x)
      simp only [List.foldl_cons, List.length_cons] at size ⊢
      omega

/-- Every registered index is the index of a registration, so it fits 64 bits. -/
theorem lt_of_mem_pqRegisteredIndices {pre : BeaconState preset .hegota} {index : Nat}
    (member : index ∈ pqRegisteredIndices pre) : index < 2 ^ 64 := by
  unfold pqRegisteredIndices at member
  rw [← Array.foldl_toList] at member
  rcases (foldl_insert_spec (fun r : ValidatorPQRegistration => r.validatorIndex.toNat) _ ∅).1
    index member with empty | ⟨r, -, rfl⟩
  · simp at empty
  · exact r.validatorIndex.toNat_lt

/-- The upgrade keeps at most the count of pending deposits: it may remove some. -/
theorem computePendingDeposits_size_le (pre : BeaconState preset .hegota) :
    (computePendingDeposits pre).size ≤ (pre.pendingDeposits (by decide)).data.size :=
  Array.size_filterMap_le

/-! ## The upgrade to PQ: the merge of consolidation entries, then the merged upgrade -/

/-- A successful upgrade to PQ merges the consolidation entries, then upgrades the merged state.

It first removes the registrations written after the finalized slot (spec cf754297d).

From spec 1747ff569 nothing restarts the departure queues, so the result is the merged upgrade. -/
theorem upgradeToPq_merged {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ∃ merged mid,
      mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged ∧
      upgradeToPqMerged config (registrationThresholds (removeUnfinalizedRegistrations pre))
        merged = .ok mid ∧ mid = post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨-, -, ⟨merged, thresholds⟩, computed, upgraded⟩ := ok
  have pass := mapError_ok_iff.mp computed
  have named : registrationThresholds (removeUnfinalizedRegistrations pre) = thresholds := by
    unfold registrationThresholds
    rw [pass]
  have merge : mergeConsolidationRegistrations
    (removeUnfinalizedRegistrations pre) = .ok merged := by
    unfold mergeConsolidationRegistrations
    rw [pass]
    rfl
  refine ⟨merged, post, merge, ?_, rfl⟩
  rw [named]
  exact upgraded

/-- The lookahead of proposers does not read the departure queues. -/
theorem initializeProposerLookahead_queues {fork : Base.Fork} (s : BeaconState preset fork)
    (exit earliestExit consolidation earliestConsolidation) :
    initializeProposerLookahead { s with
      exitBalanceToConsume := exit, earliestExitEpoch := earliestExit,
      consolidationBalanceToConsume := consolidation,
      earliestConsolidationEpoch := earliestConsolidation } = initializeProposerLookahead s :=
  rfl

/-- Two Heze states that agree on the slot, the block header and the latest bid.

They also agree on the builders and their payments and withdrawals. -/
def MergeFrame (a b : BeaconState preset .hegota) : Prop :=
  a.slot = b.slot ∧ a.latestBlockHeader = b.latestBlockHeader ∧ a.builders = b.builders ∧
    a.builderPendingPayments = b.builderPendingPayments ∧
    a.builderPendingWithdrawals = b.builderPendingWithdrawals ∧
    a.latestExecutionPayloadBid = b.latestExecutionPayloadBid

private theorem mergeFrame_trans {a b c : BeaconState preset .hegota} (first : MergeFrame a b)
    (second : MergeFrame b c) : MergeFrame a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := first
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := second
  exact ⟨h1.trans k1, h2.trans k2, h3.trans k3, h4.trans k4, h5.trans k5, h6.trans k6⟩

private theorem mergeFrame_setBalance {s t : BeaconState preset .hegota} {i : ValidatorIndex}
    {b : Gwei} (set : s.setBalance i b = .ok t) : MergeFrame t s := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mergeFrame_setValidator {s t : BeaconState preset .hegota} {i : ValidatorIndex}
    {v : Validator} (set : s.setValidator i v = .ok t) : MergeFrame t s := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mergeFrame_increaseBalance {s t : BeaconState preset .hegota} {i : ValidatorIndex}
    {d : Gwei} (computed : increaseBalance s i d = .ok t) : MergeFrame t s := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact mergeFrame_setBalance set

private theorem mergeFrame_decreaseBalance {s t : BeaconState preset .hegota} {i : ValidatorIndex}
    {d : Gwei} (computed : decreaseBalance s i d = .ok t) : MergeFrame t s := by
  unfold decreaseBalance at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, -, set⟩ := computed
  exact mergeFrame_setBalance set

/-! ### The steps of the merge -/

/-- The transfers that the second loop of `process_validator_pq_registrations` applies, in order.

Each is a source, its target and the amount moved (b2ac52cef, fork.md :182–193).

They are the pairs of `getConsolidationTargets` whose target holds a threshold.

Their source is active, and their target is below its fixed threshold in turn.

An applied transfer may move nothing, when the source has no balance; a skipped pair is absent.

The list is empty when either loop fails. -/
def appliedTransfers (pre : BeaconState preset .hegota) :
    List (ValidatorIndex × ValidatorIndex × Gwei) :=
  match upgradeCredentials pre with
  | .ok (creds, thresholds) =>
    match (getConsolidationTargets creds).foldlM (applyCappedConsolidation thresholds)
        (creds, []) with
    | .ok (_, applied) => applied
    | .error _ => []
  | .error _ => []

/-- The source and target of each applied transfer, in order. -/
def appliedConsolidations (pre : BeaconState preset .hegota) :
    List (ValidatorIndex × ValidatorIndex) :=
  (appliedTransfers pre).map fun t => (t.1, t.2.1)

/-- A balance less its remainder is a whole number of increments. -/
theorem aligned_rounded {preset : Preset} (b : Gwei) :
    (b - b % preset.EFFECTIVE_BALANCE_INCREMENT) % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  have le : b % preset.EFFECTIVE_BALANCE_INCREMENT ≤ b := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_mod]
  simp [Nat.sub_mod_eq_zero_of_mod_eq]

/-- The source and target of an applied transfer are an applied pair. -/
theorem mem_appliedConsolidations_of_transfer {pre : BeaconState preset .hegota}
    {source target : ValidatorIndex} {amount : Gwei}
    (member : (source, target, amount) ∈ appliedTransfers pre) :
    (source, target) ∈ appliedConsolidations pre :=
  List.mem_map_of_mem (f := fun t => (t.1, t.2.1)) member

/-- A transfer changes only the source's effective balance in its validator record. -/
def sourceRecord (preset : Preset) (_epoch : Epoch) (balance : Gwei) (v : Validator) :
    Validator :=
  { v with
    effectiveBalance := min v.effectiveBalance
      (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) }

/-- One pass of the second loop skips its pair, or applies it and appends its transfer.

It applies the pair only when its target recorded a threshold and its source is active.

The target must also be below its fixed threshold.

The amount is the source's balance, or the target's room below that cap if smaller. -/
theorem applyCappedConsolidation_ok {thresholds : Std.TreeMap Nat Gwei}
    {s s' : BeaconState preset .hegota}
    {acc acc' : List (ValidatorIndex × ValidatorIndex × Gwei)} {p : ValidatorIndex × ValidatorIndex}
    (ok : applyCappedConsolidation thresholds (s, acc) p = .ok (s', acc')) :
    (s' = s ∧ acc' = acc) ∨
      (thresholds.contains p.2.toNat = true ∧
        (∃ u, getValidator s p.1 = .ok u ∧
          (u.activationEpoch > getCurrentEpoch s || u.slashed) = false) ∧
        ∃ tb sb, getBalance s p.2 = .ok tb ∧ tb < thresholds.getD p.2.toNat 0 ∧
          getBalance s p.1 = .ok sb ∧
          applyUpgradeConsolidation s p.1 p.2 (min sb (thresholds.getD p.2.toNat 0 - tb)) =
            .ok s' ∧
          acc' = acc ++ [(p.1, p.2, min sb (thresholds.getD p.2.toNat 0 - tb))]) := by
  unfold applyCappedConsolidation at ok
  dsimp only at ok
  obtain ⟨u, uOk, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    exact .inl ⟨ok.1.symm, ok.2.symm⟩
  rename_i eligible
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    exact .inl ⟨ok.1.symm, ok.2.symm⟩
  rename_i contains
  simp only [Bool.not_eq_true', Bool.not_eq_false] at contains
  obtain ⟨tb, tbOk, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    exact .inl ⟨ok.1.symm, ok.2.symm⟩
  · rename_i below
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨sb, sbOk, _, applied, rfl, rfl⟩ := ok
    exact .inr ⟨contains, ⟨u, uOk, Bool.eq_false_iff.mpr eligible⟩, tb, sb, tbOk,
      UInt64.not_le.mp below, sbOk, applied, rfl⟩

/-- The second loop applies a sublist of its pairs, in order, and appends exactly their transfers.

Each applied target recorded a threshold. -/
theorem foldlM_applyCappedConsolidation_ok {thresholds : Std.TreeMap Nat Gwei} :
    ∀ {l : List (ValidatorIndex × ValidatorIndex)} {s s' : BeaconState preset .hegota}
      {acc acc' : List (ValidatorIndex × ValidatorIndex × Gwei)},
      l.foldlM (applyCappedConsolidation thresholds) (s, acc) = .ok (s', acc') →
      ∃ applied : List (ValidatorIndex × ValidatorIndex × Gwei),
        (applied.map fun t => (t.1, t.2.1)).Sublist l ∧ acc' = acc ++ applied ∧
        (∀ t ∈ applied, thresholds.contains t.2.1.toNat = true) ∧
        applied.foldlM (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) s = .ok s'
  | [], s, s', acc, acc', ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨[], .slnil, by simp, by simp, rfl⟩
  | p :: l, s, s', acc, acc', ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨m, macc⟩, step, rest⟩ := ok
    obtain ⟨applied, sub, rfl, recorded, fold⟩ := foldlM_applyCappedConsolidation_ok rest
    rcases applyCappedConsolidation_ok step with
      ⟨rfl, rfl⟩ | ⟨contains, -, tb, sb, -, -, -, moved, rfl⟩
    · exact ⟨applied, sub.cons p, rfl, recorded, fold⟩
    · refine ⟨(p.1, p.2, min sb (thresholds.getD p.2.toNat 0 - tb)) :: applied,
        by simpa using sub.cons_cons p, by simp, ?_, ?_⟩
      · intro q member
        rcases List.mem_cons.mp member with rfl | later
        · exact contains
        · exact recorded q later
      · rw [List.foldlM_cons, moved]
        exact fold

/-- A successful transfer: the target gains `amount`, and the source loses it.

The source keeps its balance `bal`, and `sourceRecord` describes its record.

The increment is positive, since `balance % EFFECTIVE_BALANCE_INCREMENT` fails for zero. -/
theorem applyUpgradeConsolidation_ok {b b' : BeaconState preset .hegota}
    {source target : ValidatorIndex} {amount : Gwei}
    (ok : applyUpgradeConsolidation b source target amount = .ok b') :
    ∃ b1 b2 sv bal, increaseBalance b target amount = .ok b1 ∧
      decreaseBalance b1 source amount = .ok b2 ∧ getValidator b2 source = .ok sv ∧
      getBalance b2 source = .ok bal ∧ preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
      b2.setValidator source (sourceRecord preset (getCurrentEpoch b) bal sv) = .ok b' := by
  unfold applyUpgradeConsolidation at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨b1, inc, b2, dec, sv, svOk, bal, balOk, ok⟩ := ok
  by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
  · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  simp only [zero, ↓reduceIte] at ok
  exact ⟨b1, b2, sv, bal, inc, dec, svOk, balOk, zero, ok⟩

/-- A transfer keeps the slot. -/
theorem applyUpgradeConsolidation_slot {b b' : BeaconState preset .hegota}
    {source target : ValidatorIndex} {amount : Gwei}
    (ok : applyUpgradeConsolidation b source target amount = .ok b') :
    b'.slot = b.slot := by
  obtain ⟨_, _, _, _, inc, dec, -, -, -, set⟩ := applyUpgradeConsolidation_ok ok
  obtain ⟨_, set'⟩ := increaseBalance_ok inc
  obtain ⟨_, rfl⟩ := setBalance_ok set'
  unfold decreaseBalance at dec
  simp only [bind_ok_iff] at dec
  obtain ⟨_, -, set2⟩ := dec
  obtain ⟨_, rfl⟩ := setBalance_ok set2
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-- An invariant preserved by each transfer at the original slot holds after the fold. -/
theorem applyUpgradeConsolidations_invariant {pre first : BeaconState preset .hegota}
    {transfers : List (ValidatorIndex × ValidatorIndex × Gwei)}
    (P : BeaconState preset .hegota → Prop)
    (step : ∀ b source target amount b1 b2 sv bal b', (source, target, amount) ∈ transfers →
      b.slot = pre.slot → P b → increaseBalance b target amount = .ok b1 →
      decreaseBalance b1 source amount = .ok b2 → getValidator b2 source = .ok sv →
      getBalance b2 source = .ok bal → preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 →
      b2.setValidator source (sourceRecord preset (getCurrentEpoch pre) bal sv) = .ok b' → P b')
    (start : P pre)
    (fold : transfers.foldlM (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) pre =
      .ok first) :
    P first ∧ first.slot = pre.slot := by
  refine foldlM_ok_invariant_of_mem (fun b => P b ∧ b.slot = pre.slot) ?_ ⟨start, rfl⟩ fold
  intro b ⟨source, target, amount⟩ b' member ⟨held, slot⟩ moved
  obtain ⟨b1, b2, sv, bal, inc, dec, svOk, balOk, nonzero, set⟩ :=
    applyUpgradeConsolidation_ok moved
  have epoch : getCurrentEpoch b = getCurrentEpoch pre := by simp only [getCurrentEpoch, slot]
  rw [epoch] at set
  exact ⟨step b source target amount b1 b2 sv bal b' member slot held inc dec svOk balOk nonzero
    set,
    (applyUpgradeConsolidation_slot moved).trans slot⟩

/-- What the second loop of `process_validator_pq_registrations` writes over a validator.

It keeps every field but the credentials and the effective balance.

The first byte of the credentials stays, or turns `0x01` into `0x02`, and bytes 1 to 31 stay. -/
def RegistrationWrite (v w : Validator) : Prop :=
  w = { v with
    withdrawalCredentials := w.withdrawalCredentials
    effectiveBalance := w.effectiveBalance } ∧
  (w.withdrawalCredentials[0] = v.withdrawalCredentials[0] ∨
    (v.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
      w.withdrawalCredentials[0] = COMPOUNDING_WITHDRAWAL_PREFIX[0])) ∧
  ∀ j (h : j < 32), 1 ≤ j → w.withdrawalCredentials[j] = v.withdrawalCredentials[j]

/-- The switch to compounding credentials keeps every byte after the first. -/
theorem upgradeCompoundingCredentials_bytes (v : Validator) (j : Nat) (h : j < 32) (one : 1 ≤ j) :
    (upgradeCompoundingCredentials v).withdrawalCredentials[j] = v.withdrawalCredentials[j] := by
  unfold upgradeCompoundingCredentials
  split
  · exact Vector.getElem_set_ne (by decide) h (by omega)
  · rfl

/-- The switch to compounding credentials writes only their first byte, `0x01` to `0x02`. -/
theorem upgradeCompoundingCredentials_spec (v : Validator) :
    upgradeCompoundingCredentials v =
        { v with
          withdrawalCredentials := (upgradeCompoundingCredentials v).withdrawalCredentials } ∧
      ((upgradeCompoundingCredentials v).withdrawalCredentials[0] = v.withdrawalCredentials[0] ∨
        (v.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
          (upgradeCompoundingCredentials v).withdrawalCredentials[0] =
            COMPOUNDING_WITHDRAWAL_PREFIX[0])) := by
  unfold upgradeCompoundingCredentials
  split
  · rename_i eth1
    refine ⟨rfl, .inr ⟨?_, by simp⟩⟩
    simpa [hasEth1WithdrawalCredential] using eth1
  · exact ⟨rfl, .inl rfl⟩

private theorem uint64_min_le_right' (a b : UInt64) : min a b ≤ b := by
  rw [UInt64.min_def]
  split
  · assumption
  · exact UInt64.le_refl _

private theorem uint64_toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def]
  split
  · rename_i h; exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)).symm
  · rename_i h
    have := mt UInt64.le_iff_toNat_le.mpr h
    exact (Nat.min_eq_right (by omega)).symm

/-- The threshold of a registration is at most `MAX_EFFECTIVE_BALANCE_PQ` with ordered caps. -/
theorem registrationThreshold_le
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA ∧
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    {raw : UInt16} {v : Validator} {t : Gwei} (ok : registrationThreshold preset raw v = .ok t) :
    t ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  unfold registrationThreshold at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨threshold, -, ok⟩ := ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    unfold getMaxEffectiveBalance
    split
    · exact ordered.2
    · exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp ordered.1)
        (UInt64.le_iff_toNat_le.mp ordered.2))
  · rename_i inRange
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at inRange
    exact UInt64.not_lt.mp inRange.2

/-- The threshold of a registration is at least `MIN_ACTIVATION_BALANCE` with ordered caps. -/
theorem le_registrationThreshold
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {raw : UInt16} {v : Validator} {t : Gwei} (ok : registrationThreshold preset raw v = .ok t) :
    preset.MIN_ACTIVATION_BALANCE ≤ t := by
  unfold registrationThreshold at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨threshold, -, ok⟩ := ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    unfold getMaxEffectiveBalance
    split
    · exact ordered
    · exact UInt64.le_refl _
  · rename_i inRange
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at inRange
    exact UInt64.not_lt.mp inRange.1

/-- The threshold of a registration is a whole number of increments when the preset's caps are. -/
theorem registrationThreshold_aligned (aligned : MaxEffectiveBalancesAligned preset)
    {raw : UInt16} {v : Validator} {t : Gwei} (ok : registrationThreshold preset raw v = .ok t) :
    t % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  unfold registrationThreshold at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨threshold, thresholdOk, ok⟩ := ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    unfold getMaxEffectiveBalance
    split
    · exact aligned.2.2.1
    · exact aligned.2.1
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    have product := (Uint64.mulChecked_ok_iff.mp (mapError_ok_iff.mp thresholdOk))
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, product.2]
    simp

/-- A write of a validator that keeps its key keeps the registrations that the upgrade keeps. -/
theorem nonLegacyRegistrations_setValidator {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {v w : Validator} (found : getValidator s i = .ok v)
    (set : s.setValidator i w = .ok t) (key : w.pubkey = v.pubkey) :
    nonLegacyRegistrations t = nonLegacyRegistrations s := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidator_eq_ok_iff.mp found
  have legacy : ((s.putValidator i.toNat inside w).validators.data.map fun v =>
      computeLegacyXmssPubkey v.pubkey.bytes) =
      s.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes := by
    apply Array.ext_getElem?
    intro j
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_map, Array.getElem?_set]
    split
    · rename_i same
      subst same
      simp [read, key]
    · rfl
  rw [nonLegacyRegistrations_eq_filter, nonLegacyRegistrations_eq_filter, legacy]
  rfl

/-- The thresholds that the first loop records, by position.

Each belongs to a self-registration of `registered` at its position.

It is the greater of the resolved request and the effective balance before transfers. -/
def ThresholdsOk (preset : Preset) (registered : Array ValidatorPQRegistration)
    (thresholds : Std.TreeMap Nat Gwei) : Prop :=
  ∀ i t, thresholds[i]? = some t → (∃ r ∈ registered, r.validatorIndex.toNat = i) ∧
    ∃ raw v request, registrationThreshold preset raw v = .ok request ∧
      t = max request v.effectiveBalance

/-- What one write of the first or third loop does to a validator `v`, giving `w`.

It keeps the effective balance, caps it, or gives a target its balance in whole increments, capped.

For a target, the rounded balance itself witnesses the aligned cap: the fill cannot overshoot.

The index holds a self-registration of `registered`. -/
def ThresholdWrite (targets : List ValidatorIndex) (registered : Array ValidatorPQRegistration)
    (b : BeaconState preset .hegota) (i : ValidatorIndex) (v w : Validator) : Prop :=
  RegistrationWrite v w ∧
    (w.effectiveBalance = v.effectiveBalance ∨
      ∃ m, m = w.effectiveBalance ∧
        (MaxEffectiveBalancesAligned preset → m % preset.EFFECTIVE_BALANCE_INCREMENT = 0) ∧
        ((i ∉ targets ∧ w.effectiveBalance = min v.effectiveBalance m) ∨
          (i ∈ targets ∧ ∃ bal, getBalance b i = .ok bal ∧
            w.effectiveBalance = min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) m))) ∧
    ∃ r ∈ registered, r.validatorIndex = i

/-- A successful pass of the third loop for the threshold `t` at position `i`.

This is fork.md :194–203 at 60f972c2b.

It reads the validator.

An applied target's effective balance becomes its balance in whole increments, capped.

The threshold map stays fixed. -/
theorem raiseThresholdStep_ok {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {th th' : Std.TreeMap Nat Gwei} {i : Nat} {t : Gwei}
    (ok : raiseThresholdStep targets (b, th) (i, t) = .ok (b', th')) :
    ∃ v, getValidator b i.toUInt64 = .ok v ∧
      ((i.toUInt64 ∉ targets ∧ b' = b ∧ th' = th) ∨
        (i.toUInt64 ∈ targets ∧ ∃ bal, getBalance b i.toUInt64 = .ok bal ∧
          b.setValidator i.toUInt64
            { v with effectiveBalance := (min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT)
              t) } = .ok b' ∧ th' = th))
    := by
  unfold raiseThresholdStep at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨v, vOk, ok⟩ := ok
  refine ⟨v, vOk, ?_⟩
  by_cases target : i.toUInt64 ∈ targets
  · have contains : targets.contains i.toUInt64 = true := by simpa using target
    simp only [contains, ↓reduceIte, bind_ok_iff] at ok
    obtain ⟨bal, balOk, ok⟩ := ok
    by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
    · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
    simp only [zero, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
      at ok
    obtain ⟨b1, set, rfl, rfl⟩ := ok
    exact .inr ⟨target, bal, balOk, set, rfl⟩
  · have contains : targets.contains i.toUInt64 = false := by simpa using target
    simp only [contains, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at ok
    exact .inl ⟨target, ok.1.symm, ok.2.symm⟩

/-- No third-loop step changes the map used for filling. -/
theorem raiseThresholds_fixed {targets : List ValidatorIndex}
    {thresholds out : Std.TreeMap Nat Gwei}
    {first second : BeaconState preset .hegota}
    (fold : raiseThresholds targets thresholds first = .ok (second, out)) : out = thresholds := by
  unfold raiseThresholds at fold
  refine foldlM_ok_invariant (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
    st.2 = thresholds) ?_ rfl fold
  rintro ⟨b, th⟩ ⟨i, t⟩ ⟨b', th'⟩ held step
  obtain ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩ := raiseThresholdStep_ok step <;> exact held

/-- Every target touched so far fits its own threshold, even if a later source is also a target. -/
def TargetsFit (targets : List ValidatorIndex) (thresholds : Std.TreeMap Nat Gwei)
    (b : BeaconState preset .hegota) : Prop :=
  ∀ i ∈ targets, ∃ bal, b.balances.data[i.toNat]? = some bal ∧ bal ≤ thresholds.getD i.toNat 0

theorem fills_fit {thresholds : Std.TreeMap Nat Gwei} {s first : BeaconState preset .hegota}
    {pairs : List (ValidatorIndex × ValidatorIndex)} {applied}
    (fold : pairs.foldlM (applyCappedConsolidation thresholds) (s, []) = .ok (first, applied)) :
    TargetsFit (applied.map (·.2.1)) thresholds first := by
  refine foldlM_ok_invariant (fun st : BeaconState preset .hegota ×
      List (ValidatorIndex × ValidatorIndex × Gwei) =>
    TargetsFit (st.2.map (·.2.1)) thresholds st.1) ?_ (by simp [TargetsFit]) fold
  rintro ⟨b, acc⟩ p ⟨b', acc'⟩ held step
  rcases applyCappedConsolidation_ok step with
    ⟨rfl, rfl⟩ | ⟨_, _, tb, sb, read, below, _, moved, rfl⟩
  · exact held
  obtain ⟨b1, b2, _, _, inc, dec, _, _, _, set⟩ := applyUpgradeConsolidation_ok moved
  obtain ⟨_, rfl⟩ := setValidator_ok set
  intro i member
  have room := UInt64.le_iff_toNat_le.mp (show min sb (thresholds.getD p.2.toNat 0 - tb) ≤
      thresholds.getD p.2.toNat 0 - tb from Std.min_le_right)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt below)] at room
  have before : ∃ x, b.balances.data[i.toNat]? = some x ∧
      x.toNat + (if p.2.toNat = i.toNat then (min sb (thresholds.getD p.2.toNat 0 - tb)).toNat
        else 0) ≤ (thresholds.getD i.toNat 0).toNat := by
    by_cases same : p.2.toNat = i.toNat
    · rw [← same, ite_eq_left rfl]
      refine ⟨tb, getBalance_eq_ok_iff.mp read, ?_⟩
      rw [UInt64.lt_iff_toNat_lt] at below
      omega
    · have ne : i ≠ p.2 := fun h => same (congrArg UInt64.toNat h.symm)
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton, ne, or_false] at member
      obtain ⟨x, found, fits⟩ := held i member
      exact ⟨x, found, by simpa [same] using UInt64.le_iff_toNat_le.mp fits⟩
  obtain ⟨x, found, fits⟩ := before
  obtain ⟨y, yf, ye⟩ := balance_increaseBalance inc found
  obtain ⟨z, zf, ze⟩ := balance_decreaseBalance dec yf
  refine ⟨z, zf, UInt64.le_iff_toNat_le.mpr ?_⟩
  rw [ze, ye]
  split <;> omega

/-- One write of the third loop is a `ThresholdWrite`: it gives an applied target its balance. -/
theorem raiseThresholdStep_write {targets : List ValidatorIndex}
    {registered : Array ValidatorPQRegistration} {thresholds : Std.TreeMap Nat Gwei}
    (good : ThresholdsOk preset registered thresholds) {i : Nat} {t : Gwei}
    (recorded : thresholds[i]? = some t) {b b' : BeaconState preset .hegota}
    (fits : TargetsFit targets thresholds b)
    {th th' : Std.TreeMap Nat Gwei} (ok : raiseThresholdStep targets (b, th) (i, t) = .ok
    (b', th')) :
    b' = b ∨ ∃ v w, getValidator b i.toUInt64 = .ok v ∧
      b.setValidator i.toUInt64 w = .ok b' ∧ ThresholdWrite targets registered b i.toUInt64 v w :=
        by
  obtain ⟨v, vOk, ⟨-, same, -⟩ | ⟨target, bal, balOk, set, -⟩⟩ := raiseThresholdStep_ok ok
  · exact .inl same
  obtain ⟨⟨r, rIn, named⟩, -⟩ := good i t recorded
  have index : r.validatorIndex = i.toUInt64 := by
    subst named
    simp
  obtain ⟨x, found, bound⟩ := fits _ target
  rw [getBalance_eq_ok_iff.mp balOk, Option.some.injEq] at found
  subst x
  rw [← index, named, Std.TreeMap.getD_eq_getD_getElem?, recorded, Option.getD_some] at bound
  have small : bal % preset.EFFECTIVE_BALANCE_INCREMENT ≤ bal := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]; exact Nat.mod_le _ _
  have le : bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT ≤ t := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ small]
    exact Nat.le_trans (Nat.sub_le _ _) (UInt64.le_iff_toNat_le.mp bound)
  rw [UInt64.min_def, ite_eq_left le] at set
  exact .inr ⟨v, _, vOk, set, ⟨rfl, .inl rfl, fun _ _ _ => rfl⟩,
    .inr ⟨_, rfl, fun _ => aligned_rounded bal,
      .inr ⟨target, bal, balOk, by simp [UInt64.min_def]⟩⟩, r, rIn, index⟩

/-- An invariant of the third loop: each write of a validator keeps it. -/
theorem raiseThresholds_invariant {targets : List ValidatorIndex}
    {registered : Array ValidatorPQRegistration} {thresholds out : Std.TreeMap Nat Gwei}
    (good : ThresholdsOk preset registered thresholds)
    {first second : BeaconState preset .hegota} (fits : TargetsFit targets thresholds first)
    (P : BeaconState preset .hegota → Prop)
    (step : ∀ b i v w b', b.slot = first.slot → P b →
      getValidator b i = .ok v → b.setValidator i w = .ok b' →
      ThresholdWrite targets registered b i v w → P b')
    (start : P first) (fold : raiseThresholds targets thresholds first = .ok (second, out)) :
    P second ∧ second.slot = first.slot := by
  unfold raiseThresholds at fold
  refine (foldlM_ok_invariant_of_mem
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      (P st.1 ∧ st.1.slot = first.slot) ∧ TargetsFit targets thresholds st.1)
    ?_ ⟨⟨start, rfl⟩, fits⟩ fold).1
  rintro ⟨b, th⟩ ⟨i, t⟩ ⟨b', th'⟩ member ⟨⟨held, slot⟩, within⟩ written
  have recorded := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  obtain same | ⟨v, w, vOk, set, write⟩ := raiseThresholdStep_write good recorded within written
  · subst same; exact ⟨⟨held, slot⟩, within⟩
  refine ⟨⟨step b _ v w b' slot held vOk set write, ?_⟩, ?_⟩ <;>
    obtain ⟨_, rfl⟩ := setValidator_ok set
  · exact slot
  · exact within

/-- The third loop only writes validators: a property that every such write keeps holds after it. -/
theorem raiseThresholds_writes {targets : List ValidatorIndex}
    {thresholds out : Std.TreeMap Nat Gwei}
    {first second : BeaconState preset .hegota} (P : BeaconState preset .hegota → Prop)
    (step : ∀ b i w b', P b → b.setValidator i w = .ok b' → P b')
    (start : P first) (fold : raiseThresholds targets thresholds first = .ok (second, out)) :
    P second := by
  unfold raiseThresholds at fold
  refine foldlM_ok_invariant (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei => P st.1)
    ?_ start fold
  rintro ⟨b, th⟩ ⟨i, t⟩ ⟨b', th'⟩ held written
  obtain ⟨v, -, ⟨-, same, -⟩ | ⟨-, _, -, set, -⟩⟩ := raiseThresholdStep_ok written
  · subst same; exact held
  · exact step _ _ _ _ held set

/-- A successful pass of the first loop for one registration (60f972c2b, fork.md :168–182).

It reads the validator and its threshold.

It keeps a `0x01` validator at `MIN_ACTIVATION_BALANCE` as it is.

Otherwise it switches `0x01` to `0x02`, and records the threshold of a compounding validator. -/
theorem upgradeCredentialsStep_ok {s s' : BeaconState preset .hegota}
    {th th' : Std.TreeMap Nat Gwei} {r : ValidatorPQRegistration}
    (ok : upgradeCredentialsStep (s, th) r = .ok (s', th')) :
    ∃ v t, getValidator s r.validatorIndex = .ok v ∧
      registrationThreshold preset r.sweepThreshold v = .ok t ∧
      ((hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true ∧
          s' = s ∧ th' = th) ∨
        (¬ (hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true) ∧
          (hasEth1WithdrawalCredential v = true →
            s.setValidator r.validatorIndex (upgradeCompoundingCredentials v) = .ok s') ∧
          (hasEth1WithdrawalCredential v = false → s' = s) ∧
          th' = if hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) then
            th.insert r.validatorIndex.toNat (max t v.effectiveBalance) else th)) := by
  unfold upgradeCredentialsStep at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨v, vOk, t, tOk, ok⟩ := ok
  refine ⟨v, t, vOk, tOk, ?_⟩
  by_cases kept : hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true
  · simp only [kept.1, kept.2, Bool.and_self, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at ok
    exact .inl ⟨kept.1, kept.2, ok.1.symm, ok.2.symm⟩
  have notKept : (hasEth1WithdrawalCredential v && keepsEth1Credentials preset t) = false := by
    cases h1 : hasEth1WithdrawalCredential v <;> cases h2 : keepsEth1Credentials preset t <;>
      simp_all
  simp only [notKept, Bool.false_eq_true, ↓reduceIte] at ok
  refine .inr ⟨kept, ?_⟩
  cases eth1 : hasEth1WithdrawalCredential v
  · simp only [eth1, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at ok
    refine ⟨fun h => absurd h (by decide), fun _ => ?_, ?_⟩ <;> split at ok <;>
      simp_all [Except.ok.injEq, Prod.mk.injEq]
  · simp only [eth1, ↓reduceIte, bind_ok_iff] at ok
    obtain ⟨mid, set, ok⟩ := ok
    refine ⟨fun _ => ?_, fun h => absurd h (by decide), ?_⟩ <;> split at ok <;>
      simp_all [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]

/-- A property of initial effective balances and resolved requests lifts to fixed thresholds. -/
theorem upgradeCredentials_thresholds {pre creds : BeaconState preset .hegota} {thresholds}
    (ok : upgradeCredentials pre = .ok (creds, thresholds)) (E P : Gwei → Prop)
    (initial : ∀ v ∈ pre.validators.data, E v.effectiveBalance)
    (combine : ∀ raw v t, registrationThreshold preset raw v = .ok t →
      E v.effectiveBalance → P (max t v.effectiveBalance)) :
    ∀ (i : Nat) (t : Gwei), thresholds[i]? = some t → P t := by
  unfold upgradeCredentials at ok
  rw [← Array.foldlM_toList] at ok
  refine (foldlM_ok_invariant (b := (pre, ∅))
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
    (∀ v ∈ st.1.validators.data, E v.effectiveBalance) ∧
    ∀ (i : Nat) (t : Gwei), st.2[i]? = some t → P t) ?_ ⟨initial, by
      intro i t h; dsimp only at h; rw [Std.TreeMap.getElem?_emptyc] at h; cases h⟩ ok).2
  rintro ⟨b, th⟩ r ⟨b', th'⟩ ⟨held, good⟩ step
  obtain ⟨v, t, read, resolved, ⟨_, _, rfl, rfl⟩ | ⟨_, switched, kept, rfl⟩⟩ :=
    upgradeCredentialsStep_ok step
  · exact ⟨held, good⟩
  have old := held v (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp read))
  constructor
  · cases h : hasEth1WithdrawalCredential v
    · rw [kept h]; exact held
    · obtain ⟨_, rfl⟩ := setValidator_ok (switched h)
      intro u member
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
      rcases Array.mem_or_eq_of_mem_set member with prev | rfl
      · exact held _ prev
      · rw [(upgradeCompoundingCredentials_spec v).1]; exact old
  · intro j u found
    dsimp only at found
    split at found
    · rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · rw [← Option.some.inj found]; exact combine _ _ _ resolved old
      · exact good j u found
    · exact good j u found

/-- An invariant of the first loop: each switch of credentials keeps it.

The loop records only thresholds of the self-registrations that the upgrade keeps. -/
theorem upgradeCredentials_invariant {targets : List ValidatorIndex}
    {pre creds : BeaconState preset .hegota} {thresholds : Std.TreeMap Nat Gwei}
    (P : BeaconState preset .hegota → Prop)
    (step : ∀ b i v w b', b.slot = pre.slot → P b →
      getValidator b i = .ok v → b.setValidator i w = .ok b' →
      ThresholdWrite targets (upgradeValidatorRegistrations pre) b i v w → P b')
    (start : P pre) (ok : upgradeCredentials pre = .ok (creds, thresholds)) :
    P creds ∧ creds.slot = pre.slot ∧ ThresholdsOk preset
      (upgradeValidatorRegistrations pre) thresholds := by
  unfold upgradeCredentials at ok
  rw [← Array.foldlM_toList] at ok
  refine foldlM_ok_invariant_of_mem (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      P st.1 ∧ st.1.slot = pre.slot ∧ ThresholdsOk preset (upgradeValidatorRegistrations pre) st.2)
    (fun st r st' member held written => by
      obtain ⟨b, th⟩ := st
      obtain ⟨b', th'⟩ := st'
      obtain ⟨held, slot, good⟩ := held
      dsimp only at held slot good ⊢
      obtain ⟨v, t, vOk, tOk, ⟨-, -, rfl, rfl⟩ | ⟨-, switched, kept, rfl⟩⟩ :=
        upgradeCredentialsStep_ok written
      · exact ⟨held, slot, good⟩
      have rIn : r ∈ upgradeValidatorRegistrations pre := Array.mem_toList_iff.mp member
      have frame : P b' ∧ b'.slot = pre.slot := by
        cases eth1 : hasEth1WithdrawalCredential v
        · rw [kept eth1]; exact ⟨held, slot⟩
        · have set := switched eth1
          obtain ⟨uEq, uByte⟩ := upgradeCompoundingCredentials_spec v
          refine ⟨step b _ v _ b' slot held vOk set
            ⟨⟨by rw [uEq], uByte, fun j h one => upgradeCompoundingCredentials_bytes v j h one⟩,
              .inl (by rw [uEq]), ⟨r, rIn, rfl⟩⟩, ?_⟩
          obtain ⟨_, rfl⟩ := setValidator_ok set
          exact slot
      refine ⟨frame.1, frame.2, fun j u found => ?_⟩
      split at found
      · rw [Std.TreeMap.getElem?_insert] at found
        split at found
        · rename_i same
          simp only [Option.some.injEq] at found
          subst found
          have same : r.validatorIndex.toNat = j := by simpa using same
          exact ⟨⟨r, rIn, same⟩, _, _, _, tOk, rfl⟩
        · exact good j u found
      · exact good j u found)
    ?_ ok
  refine ⟨start, rfl, fun j u found => ?_⟩
  rw [Std.TreeMap.getElem?_emptyc] at found
  cases found

/-- The first loop writes only credentials.

It keeps the registrations, the keys, the balances, the size of the registry and the slot.

So it keeps the pairs of `get_consolidation_targets`. -/
theorem upgradeCredentials_frame {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds)) :
    creds.validatorPqRegistrations = pre.validatorPqRegistrations ∧
      upgradeValidatorRegistrations creds = upgradeValidatorRegistrations pre ∧
      getConsolidationTargets creds = getConsolidationTargets pre ∧
      creds.validators.data.size = pre.validators.data.size ∧ creds.balances = pre.balances ∧
      creds.slot = pre.slot := by
  obtain ⟨⟨regs, keys, size, bal, queue⟩, slot, -⟩ := upgradeCredentials_invariant (targets := [])
    (fun b => b.validatorPqRegistrations = pre.validatorPqRegistrations ∧
      nonLegacyRegistrations b = nonLegacyRegistrations pre ∧
      b.validators.data.size = pre.validators.data.size ∧ b.balances = pre.balances ∧
      b.pendingConsolidations = pre.pendingConsolidations)
    (fun b i v w b' _ ⟨regs, keys, size, bal, queue⟩ vOk set ⟨⟨wEq, _⟩, _⟩ => by
      have keys' := nonLegacyRegistrations_setValidator vOk set (by rw [wEq])
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact ⟨regs, keys'.trans keys, by simp [BeaconState.putValidator, size], bal, queue⟩)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ok
  refine ⟨regs, ?_, ?_, size, bal, slot⟩
  · unfold upgradeValidatorRegistrations
    rw [keys]
  unfold getConsolidationTargets
  rw [keys, queue]

/-- The applied pairs are a sublist of the pairs of `getConsolidationTargets`. -/
theorem appliedConsolidations_sublist (pre : BeaconState preset .hegota) :
    (appliedConsolidations pre).Sublist (getConsolidationTargets pre) := by
  unfold appliedConsolidations appliedTransfers
  split
  · rename_i creds thresholds credsOk
    rw [← (upgradeCredentials_frame credsOk).2.2.1]
    split
    · rename_i fold
      obtain ⟨applied, sub, rfl, -, -⟩ := foldlM_applyCappedConsolidation_ok fold
      simpa using sub
    · simp
  · simp

/-- A successful `process_validator_pq_registrations` runs its three loops.

The first switches credentials and records the thresholds, which `ThresholdsOk` describes.

The second moves each applied source's balance.

The third keeps the thresholds and gives each applied target its balance.

Only the applied targets count as targets. -/
theorem processValidatorPqRegistrations_ok {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei} (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∃ creds thresholds first,
      upgradeCredentials pre = .ok (creds, thresholds) ∧
      (appliedConsolidations pre).Sublist (getConsolidationTargets pre) ∧
      (appliedTransfers pre).foldlM
        (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) creds =
        .ok first ∧
      raiseThresholds ((appliedConsolidations pre).map (·.2)) thresholds first =
        .ok (merged, out) := by
  unfold processValidatorPqRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨⟨creds, thresholds⟩, credsOk, ⟨first, applied⟩, firstFold, secondFold⟩ := ok
  have named : appliedTransfers pre = applied := by
    simp only [appliedTransfers, credsOk, firstFold]
  obtain ⟨applied', -, rfl, -, moved⟩ := foldlM_applyCappedConsolidation_ok firstFold
  refine ⟨creds, thresholds, first, credsOk, appliedConsolidations_sublist pre, ?_, ?_⟩
  · rw [named]; simpa using moved
  · rw [appliedConsolidations, named, List.map_map]; exact secondFold

/-- The state that `process_validator_pq_registrations` leaves comes with its thresholds. -/
theorem mergeConsolidationRegistrations_eq_ok {pre merged : BeaconState preset .hegota} :
    mergeConsolidationRegistrations pre = .ok merged ↔
      ∃ out, processValidatorPqRegistrations pre = .ok (merged, out) := by
  unfold mergeConsolidationRegistrations
  cases h : processValidatorPqRegistrations pre with
  | error e => simp [Functor.map, Except.map]
  | ok r =>
    obtain ⟨m, o⟩ := r
    simp [Functor.map, Except.map]

/-- A successful `process_validator_pq_registrations` runs its three loops.

`processValidatorPqRegistrations_ok` states them. -/
theorem mergeConsolidationRegistrations_ok {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    ∃ creds thresholds first,
      upgradeCredentials pre = .ok (creds, thresholds) ∧
      (appliedConsolidations pre).Sublist (getConsolidationTargets pre) ∧
      (appliedTransfers pre).foldlM
        (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) creds =
        .ok first ∧
      ∃ out, raiseThresholds ((appliedConsolidations pre).map (·.2)) thresholds first =
        .ok (merged, out) := by
  obtain ⟨out, ok⟩ := mergeConsolidationRegistrations_eq_ok.mp ok
  obtain ⟨creds, thresholds, first, credsOk, sub, firstFold, secondFold⟩ :=
    processValidatorPqRegistrations_ok ok
  exact ⟨creds, thresholds, first, credsOk, sub, firstFold, out, secondFold⟩

/-- Replaying the applied transfers ends with each target within its fixed threshold. -/
theorem applied_fit {pre merged creds first : BeaconState preset .hegota} {thresholds}
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (moves : (appliedTransfers pre).foldlM
      (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) creds = .ok first) :
    TargetsFit ((appliedConsolidations pre).map (·.2)) thresholds first := by
  obtain ⟨_, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp ok
  unfold processValidatorPqRegistrations at pass
  simp only [bind_ok_iff] at pass
  obtain ⟨⟨c, th⟩, h, ⟨b, a⟩, fold, _⟩ := pass
  rw [credsOk, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have fits := fills_fit fold
  simp only [appliedConsolidations, appliedTransfers, credsOk, fold, List.map_map] at moves ⊢
  obtain ⟨xs, _, rfl, _, replay⟩ := foldlM_applyCappedConsolidation_ok fold
  rw [replay, Except.ok.injEq] at moves
  subst first
  exact fits

/-- An invariant of the three loops: each write of a validator and each move of a source keep it.

The writes of the first and third loops are `ThresholdWrite`s with the applied targets. -/
theorem mergeConsolidationRegistrations_invariant {pre merged : BeaconState preset .hegota}
    (P : BeaconState preset .hegota → Prop)
    (write : ∀ b i v w b', b.slot = pre.slot → P b →
      getValidator b i = .ok v → b.setValidator i w = .ok b' →
      ThresholdWrite ((appliedConsolidations pre).map (·.2)) (upgradeValidatorRegistrations pre)
        b i v w → P b')
    (move : ∀ b source target amount b1 b2 sv bal b',
      (source, target, amount) ∈ appliedTransfers pre → b.slot = pre.slot → P b →
      increaseBalance b target amount = .ok b1 → decreaseBalance b1 source amount = .ok b2 →
      getValidator b2 source = .ok sv → getBalance b2 source = .ok bal →
      preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 →
      b2.setValidator source (sourceRecord preset (getCurrentEpoch pre) bal sv) = .ok b' → P b')
    (start : P pre) (ok : mergeConsolidationRegistrations pre = .ok merged) :
    P merged ∧ merged.slot = pre.slot := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, secondFold⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨held, credsSlot, good⟩ := upgradeCredentials_invariant P write start credsOk
  have epoch : getCurrentEpoch creds = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, credsSlot]
  obtain ⟨held, firstSlot⟩ := applyUpgradeConsolidations_invariant P
    (fun b source target amount b1 b2 sv bal b' member slot held inc dec svOk balOk nonzero set =>
      move b source target amount b1 b2 sv bal b' member (slot.trans credsSlot) held inc dec svOk
        balOk nonzero (by rw [← epoch]; exact set)) held firstFold
  obtain ⟨out, secondFold⟩ := secondFold
  obtain ⟨held, mergedSlot⟩ := raiseThresholds_invariant good (applied_fit ok credsOk firstFold) P
    (fun b i v w b' slot held vOk set written =>
      write b i v w b' (slot.trans (firstSlot.trans credsSlot)) held vOk set written) held
    secondFold
  exact ⟨held, mergedSlot.trans (firstSlot.trans credsSlot)⟩

/-- The invariant of the three loops, read over the capped loop (b2ac52cef).

Each transfer also reads its source's balance `sb` in the state it starts from.

The amount is at most `sb`, since the loop moves `min(sb, room)`.

A pair that applies is a pair of `getConsolidationTargets`. -/
theorem mergeConsolidationRegistrations_invariant_fits {pre merged : BeaconState preset .hegota}
    (P : BeaconState preset .hegota → Prop)
    (write : ∀ b i v w b', b.slot = pre.slot → P b →
      getValidator b i = .ok v → b.setValidator i w = .ok b' →
      ThresholdWrite ((appliedConsolidations pre).map (·.2)) (upgradeValidatorRegistrations pre)
        b i v w → P b')
    (move : ∀ b source target amount sb b1 b2 sv bal b',
      (source, target) ∈ getConsolidationTargets pre → b.slot = pre.slot → P b →
      getBalance b source = .ok sb → amount ≤ sb →
      increaseBalance b target amount = .ok b1 → decreaseBalance b1 source amount = .ok b2 →
      getValidator b2 source = .ok sv → getBalance b2 source = .ok bal →
      preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 →
      b2.setValidator source (sourceRecord preset (getCurrentEpoch pre) bal sv) = .ok b' → P b')
    (start : P pre) (ok : mergeConsolidationRegistrations pre = .ok merged) :
    P merged ∧ merged.slot = pre.slot := by
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp ok
  unfold processValidatorPqRegistrations at pass
  simp only [bind_ok_iff] at pass
  obtain ⟨⟨creds, thresholds⟩, credsOk, ⟨first, applied⟩, fold, raise⟩ := pass
  have named : appliedTransfers pre = applied := by
    simp only [appliedTransfers, credsOk, fold]
  obtain ⟨held, credsSlot, good⟩ := upgradeCredentials_invariant P write start credsOk
  obtain ⟨-, -, targets, -, -, -⟩ := upgradeCredentials_frame credsOk
  rw [targets] at fold
  -- Each pass of the capped loop skips its pair, or applies one transfer of at most `sb`.
  obtain ⟨held, firstSlot⟩ := foldlM_ok_invariant_of_mem
    (fun st : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex × Gwei) =>
      P st.1 ∧ st.1.slot = pre.slot)
    (fun st p st' member ⟨held, slot⟩ step => by
      obtain ⟨b, acc⟩ := st
      obtain ⟨b', acc'⟩ := st'
      dsimp only at held slot ⊢
      rcases applyCappedConsolidation_ok step with
        ⟨rfl, -⟩ | ⟨-, -, tb, sb, -, -, sbOk, moved, -⟩
      · exact ⟨held, slot⟩
      obtain ⟨b1, b2, sv, bal, inc, dec, svOk, balOk, nonzero, set⟩ :=
        applyUpgradeConsolidation_ok moved
      have epoch : getCurrentEpoch b = getCurrentEpoch pre := by
        simp only [getCurrentEpoch, slot]
      have fits : min sb (thresholds.getD p.2.toNat 0 - tb) ≤ sb := by
        rw [UInt64.min_def]
        split
        · exact UInt64.le_refl _
        · rename_i above
          exact UInt64.le_of_lt (UInt64.not_le.mp above)
      exact ⟨move b p.1 p.2 _ sb b1 b2 sv bal b' member slot held sbOk fits inc dec svOk balOk
        nonzero (by rw [← epoch]; exact set), (applyUpgradeConsolidation_slot moved).trans slot⟩)
    ⟨held, credsSlot⟩ fold
  have applyTargets : applied.map (·.2.1) = (appliedConsolidations pre).map (·.2) := by
    simp [appliedConsolidations, named, List.map_map, Function.comp_def]
  rw [applyTargets] at raise
  have fits := fills_fit fold
  rw [applyTargets] at fits
  obtain ⟨held, mergedSlot⟩ := raiseThresholds_invariant good fits P
    (fun b i v w b' slot held vOk set written =>
      write b i v w b' (slot.trans firstSlot) held vOk set written) held raise
  exact ⟨held, mergedSlot.trans firstSlot⟩

/-- Each applied target recorded a threshold in the first loop. -/
theorem appliedConsolidations_recorded {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (credsOk : upgradeCredentials pre = .ok
    (creds, thresholds)) :
    ∀ p ∈ appliedConsolidations pre, thresholds.contains p.2.toNat = true := by
  unfold appliedConsolidations appliedTransfers
  simp only [credsOk]
  split
  · rename_i fold
    obtain ⟨applied, -, rfl, recorded, -⟩ := foldlM_applyCappedConsolidation_ok fold
    intro p member
    obtain ⟨t, tIn, rfl⟩ := List.mem_map.mp member
    exact recorded t tIn
  · simp

/-- Each applied transfer's source is in the registry: the loop read its record. -/
theorem appliedTransfers_source_lt {pre : BeaconState preset .hegota}
    {t : ValidatorIndex × ValidatorIndex × Gwei} (member : t ∈ appliedTransfers pre) :
    t.1.toNat < pre.validators.data.size := by
  unfold appliedTransfers at member
  split at member
  · rename_i creds thresholds credsOk
    obtain ⟨-, -, -, size, -, -⟩ := upgradeCredentials_frame credsOk
    split at member
    · rename_i st applied fold
      refine size ▸ (foldlM_ok_invariant
        (fun st : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex × Gwei) =>
          st.1.validators.data.size = creds.validators.data.size ∧
            ∀ u ∈ st.2, u.1.toNat < creds.validators.data.size)
        (fun st p st' ⟨sized, inside⟩ step => ?_) ⟨rfl, by simp⟩ fold).2 t member
      obtain ⟨b, acc⟩ := st
      obtain ⟨b', acc'⟩ := st'
      dsimp only at sized inside ⊢
      rcases applyCappedConsolidation_ok step with
        ⟨rfl, rfl⟩ | ⟨-, ⟨u, uOk, -⟩, tb, sb, -, -, -, moved, rfl⟩
      · exact ⟨sized, inside⟩
      have read := getValidator_eq_ok_iff.mp uOk
      have here : p.1.toNat < b.validators.data.size := (Array.getElem?_eq_some_iff.mp read).1
      -- A transfer writes balances and one record, so it keeps the registry's size.
      obtain ⟨_, _, _, _, inc, dec, -, -, -, set⟩ := applyUpgradeConsolidation_ok moved
      obtain ⟨_, set1⟩ := increaseBalance_ok inc
      obtain ⟨_, rfl⟩ := setBalance_ok set1
      obtain ⟨_, set2⟩ := decreaseBalance_ok dec
      obtain ⟨_, rfl⟩ := setBalance_ok set2
      obtain ⟨_, rfl⟩ := setValidator_ok set
      refine ⟨by simpa [BeaconState.putValidator, BeaconState.putBalance] using sized,
        fun u uIn => ?_⟩
      rcases List.mem_append.mp uIn with old | new
      · exact inside u old
      · rw [List.mem_singleton.mp new]
        exact sized ▸ here
    · cases member
  · cases member

/-- The merge of consolidation entries keeps the slot, the block header and the latest bid.

It also keeps the builders and their payments and withdrawals. -/
theorem mergeConsolidationRegistrations_frame {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) : MergeFrame merged pre := by
  refine (mergeConsolidationRegistrations_invariant (fun b => MergeFrame b pre)
    (fun _ _ _ _ _ _ frame _ set _ => mergeFrame_trans (mergeFrame_setValidator set) frame) ?_
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ok).1
  intro b _ _ _ _ _ _ _ _ _ _ frame inc dec _ _ _ set
  exact mergeFrame_trans (mergeFrame_setValidator set)
    (mergeFrame_trans (mergeFrame_decreaseBalance dec)
      (mergeFrame_trans (mergeFrame_increaseBalance inc) frame))

/-- The merge keeps the slot, so the current epoch. -/
theorem mergeConsolidationRegistrations_epoch {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    getCurrentEpoch merged = getCurrentEpoch pre := by
  simp only [getCurrentEpoch, (mergeConsolidationRegistrations_frame ok).1]

/-- Take a successful upgrade to PQ.

It assigns the validators that `computeValidators` gives on the merged state. -/
theorem upgradeToPq_validators {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged) :
    computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY merged
      (registrationThresholds (removeUnfinalizedRegistrations pre)) = .ok post.validators.data := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  subst midPost
  exact upgradeToPqMerged_validators (post := mid) upgraded

/-- A successful upgrade to PQ carries the balances of the merged state. -/
theorem upgradeToPq_balances {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged) :
    post.balances.data = merged.balances.data := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  subst midPost
  exact upgradeToPqMerged_balances (post := mid) upgraded

/-- Take a successful upgrade to PQ.

It keeps the slot and header.

It gives the builders of `computeBuilders` on the merged state.

Their pending payments and withdrawals are those of spec ff6b25d3e.

It keeps the latest bid but for its blob commitments, whose list it carries to the PQ type. -/
theorem upgradeToPq_builderFields {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged) :
    post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      post.builders (by decide) = computeBuilders merged ∧
      computeBuilderPendingPayments merged = .ok (post.builderPendingPayments (by decide)) ∧
      computeBuilderPendingWithdrawals merged =
        .ok (post.builderPendingWithdrawals (by decide)) ∧
      post.latestExecutionPayloadBid (by decide) =
        { pre.latestExecutionPayloadBid (by decide) with
          blobKzgCommitments :=
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .pq } := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  subst midPost
  obtain ⟨slot, header, -, -, -, bid⟩ := mergeConsolidationRegistrations_frame merge
  rw [← slot, ← header, ← bid]
  exact upgradeToPqMerged_builderFields (post := mid) upgraded

/-- A successful upgrade to PQ draws its lookahead on the upgraded state. -/
theorem upgradeToPq_proposerLookahead {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  obtain ⟨_, mid, -, upgraded, midPost⟩ := upgradeToPq_merged ok
  subst midPost
  rw [initializeProposerLookahead_queues]
  exact upgradeToPqMerged_proposerLookahead (post := mid) upgraded

/-- Take the upgrade to PQ, and a validator after it.

It comes from the one at its index in the merged state.

`upgradePqValidator_bounds` relates the two. -/
theorem upgradeToPq_validator_bounds {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    {i : Nat}
    {w : Validator} (found : post.validators.data[i]? = some w) :
    ∃ v, merged.validators.data[i]? = some v ∧ w.slashed = v.slashed ∧
      w.effectiveBalance = v.effectiveBalance ∧
      w.withdrawableEpoch.toNat ≤ v.withdrawableEpoch.toNat ∧
      w.exitEpoch.toNat ≤ v.exitEpoch.toNat ∧
      (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat) := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  subst midPost
  -- The filter keeps the slot, so the epoch.
  rw [show getCurrentEpoch pre = getCurrentEpoch (removeUnfinalizedRegistrations pre) from rfl,
    ← mergeConsolidationRegistrations_epoch merge]
  exact upgradeToPqMerged_validator_bounds (post := mid) upgraded found

/-- The churn limits do not read the departure queues. -/
theorem churnLimits_queues {fork : Base.Fork} (config : Config) (s : BeaconState preset fork)
    (exit earliestExit consolidation earliestConsolidation) :
    let t := { s with
      exitBalanceToConsume := exit, earliestExitEpoch := earliestExit,
      consolidationBalanceToConsume := consolidation,
      earliestConsolidationEpoch := earliestConsolidation }
    getExitChurnLimit config t = getExitChurnLimit config s ∧
      getConsolidationChurnLimit config t = getConsolidationChurnLimit config s :=
  ⟨rfl, rfl⟩

/-- With no registration or queued pair, `process_validator_pq_registrations` keeps the state.

It switches no credentials, records no threshold and applies no consolidation. -/
theorem mergeConsolidationRegistrations_eq_self {pre : BeaconState preset .hegota}
    (none : (pre.validatorPqRegistrations (by decide)).data = #[])
    (empty : (pre.pendingConsolidations (by decide)).data = #[]) :
    mergeConsolidationRegistrations pre = .ok pre := by
  have targets : getConsolidationTargets pre = [] := by
    simp [getConsolidationTargets, consolidationPairs, nonLegacyRegistrations, none, empty]
  have kept : upgradeValidatorRegistrations pre = #[] := by
    rw [upgradeValidatorRegistrations_eq_filter, none]
    rfl
  unfold mergeConsolidationRegistrations processValidatorPqRegistrations upgradeCredentials
    raiseThresholds
  simp [targets, kept, pure, Except.pure, bind, Except.bind, Functor.map, Except.map]
  rfl

/-- A successful upgrade to PQ is at an epoch whose successor fits in 64 bits. -/
theorem upgradeToPq_epoch_lt {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (getCurrentEpoch pre).toNat + 1 < 2 ^ 64 := by
  obtain ⟨merged, mid, merge, upgraded, -⟩ := upgradeToPq_merged ok
  have slot := (mergeConsolidationRegistrations_frame merge).1
  replace upgraded := upgradeToPqMerged_redraw upgraded
  obtain ⟨_, _, upgraded, -, rfl⟩ := upgraded
  unfold upgradeToPqMergedLookahead at upgraded
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
  dsimp only at upgraded
  split at upgraded
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
  obtain ⟨committees, committeeOk, upgraded⟩ := bind_ok_iff.mp upgraded
  simp only [pure, Except.pure, Except.ok.injEq] at committeeOk
  subst committees
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
  simp only [pure, Except.pure, bind, Except.bind] at upgraded
  split at upgraded
  · cases upgraded
  rename_i sets setsOk
  rw [liftAccessor, mapError_ok_iff] at setsOk
  have next := upgradeAttestingSets_next setsOk
  simpa [getCurrentEpoch, slot] using next


/-- The upgrade of a merged Heze state rewrites its pending deposits with `computePendingDeposits`.

It reads the keys of the validators after the upgrade from `pre`. -/
theorem upgradeToPqMerged_pendingDeposits {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    (post.pendingDeposits (by decide)).data = computePendingDeposits pre := by
  replace ok := upgradeToPqMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  unfold upgradeToPqMergedLookahead at ok
  obtain ⟨validators, computed, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, paymentsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, withdrawalsOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  obtain ⟨committees, committeeOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at committeeOk
  subst committees
  obtain ⟨earliest, earliestOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨churn, churnOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  rw [upgradeAttestingSets_frame setsOk]
  rfl

/-- The upgrade of a merged Heze state keeps the amount of each pending deposit that it keeps.

It keeps those that `keptAtPqUpgrade` selects, in order, and rewrites only their keys. -/
theorem upgradeToPqMerged_pendingAmounts {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    (post.pendingDeposits (by decide)).data.toList.map (·.amount) =
      ((pre.pendingDeposits (by decide)).data.toList.filter (keptAtPqUpgrade pre)).map
        (·.amount) := by
  rw [upgradeToPqMerged_pendingDeposits ok, computePendingDeposits]
  have kept := congrArg
    (List.map fun t : Bytes32 × Gwei × Cryptography.Bls.BLSSignature × Slot => t.2.1)
    (computePendingDepositsWith_kept (upgradePqDataMap pre) pre)
  simpa only [List.map_map, Function.comp_def] using kept

/-- After the upgrade, a validator's 48-byte key is the request form of its XMSS key. -/
theorem upgradeToPqMerged_pubkey {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post)
    {i : Nat}
    (inside : i < post.validators.data.size) :
    post.validators.data[i].pubkey = requestPubkey post.validators.data[i].xmssPubkey := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPqMerged_validators ok)
  obtain ⟨w, -, eq⟩ := each i (size ▸ inside) inside
  rw [eq]
  rfl

/-- The key that `computePendingDeposits` reads from `pre` at an index is the upgraded key there.

It is the 48-byte key of the validator at that index after the upgrade, which the spec reads. -/
theorem upgradeToPqMerged_pendingKey {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post)
    {i : Nat}
    (inPre : i < pre.validators.data.size) :
    (upgradePqKeys (upgradePqData pre i) pre.validators.data[i]).pubkey =
      -- The upgrade keeps the size of the registry, so `i` is in range after it too.
      (post.validators.data[i]'((computeValidators_spec (upgradeToPqMerged_validators ok)).1 ▸
        inPre)).pubkey := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPqMerged_validators ok)
  obtain ⟨w, computed, eq⟩ := each i inPre (size ▸ inPre)
  rw [eq, upgradePqValidator_eq computed]
  -- The epochs change, and the keys read only the BLS key.
  split <;> rfl


/-! ## The window of payload timeliness committees -/

/-- The upgrade up to the proposer lookahead cuts each committee of the Heze window.

Each keeps its first `PTC_SIZE_PQ` members. -/
theorem upgradeToPqMergedLookahead_ptcWindow {config : Config}
    {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    (ok : upgradeToPqMergedLookahead config sweepThresholds pre = .ok post)
    {position : Nat}
    (inside : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    (post.ptcWindow (by decide)).elements[position].toList =
      (pre.ptcWindow (by decide)).elements[position].toList.take preset.PTC_SIZE_PQ.toNat := by
  unfold upgradeToPqMergedLookahead at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  obtain ⟨committees, committeeOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at committeeOk
  subst committees
  obtain ⟨earliest, earliestOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨churn, churnOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  -- The sets and the lookahead write no committee of the window.
  rw [upgradeAttestingSets_frame setsOk]
  simp only [Serialization.Ssz.RootedVector.elements_ofVector, Vector.getElem_map]
  -- Cutting a committee to `n` members keeps the first `n` of its list.
  have cut : ∀ {m k : Nat} (v : Vector ValidatorIndex m) (n : Nat) (h : min n m = k),
      (Vector.cast h (v.take n)).toList = v.toList.take n := fun v n h => by
    rw [Vector.toList_cast, Vector.toList_take]
  exact cut _ _ _

/-- The window that `redrawUpgradePtcWindow` returns (spec 196f71028, fork.md).

Each position `q < P` keeps its committee, for `P = SLOTS_PER_EPOCH`.

Each later position holds the committee that `computePtc` draws on the state for its slot.

That slot is `e * P + q - P`, for the current epoch `e`. -/
theorem redrawUpgradePtcWindow_getElem {post : BeaconState preset .pq}
    {window : PayloadTimelinessCommitteeWindow preset .pq}
    (ok : redrawUpgradePtcWindow post = .ok window) {position : Nat}
    (inside : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    (position < preset.SLOTS_PER_EPOCH.toNat →
      window.elements[position] = (post.ptcWindow (by decide)).elements[position]) ∧
    (preset.SLOTS_PER_EPOCH.toNat ≤ position → ∃ slot,
      ptcWindowSlot preset (getCurrentEpoch post) (position - preset.SLOTS_PER_EPOCH.toNat) =
        .ok slot ∧ computePtc post slot = .ok window.elements[position]) := by
  unfold redrawUpgradePtcWindow at ok
  obtain ⟨drawn, drawnOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  rw [initializePtcWindow_eq] at drawnOk
  obtain ⟨committees, mapped, rfl⟩ := map_ok_iff.mp drawnOk
  have entry := vector_mapM_ok_getElem mapped position inside
  simp only [Vector.getElem_range] at entry
  refine ⟨fun before => ?_, fun after => ?_⟩
  · simp [Serialization.Ssz.RootedVector.elements_ofVector, before]
  · have notBefore : ¬ position < preset.SLOTS_PER_EPOCH.toNat := Nat.not_lt.mpr after
    simp only [notBefore, ↓reduceIte, bind_ok_iff] at entry
    obtain ⟨slot, slotOk, computed⟩ := entry
    refine ⟨slot, slotOk, ?_⟩
    simp [Serialization.Ssz.RootedVector.elements_ofVector, notBefore, computed]

/-- The window after a successful upgrade of a merged Heze state (spec 196f71028, fork.md).

Let `P = SLOTS_PER_EPOCH`, and `e` be the upgrade epoch.

Each position `q < P`, of the epoch before, holds the first `PTC_SIZE_PQ` members of its committee.

Each later position holds the committee that `computePtc` draws on the upgraded state for its slot.

That slot is `e * P + q - P`. -/
theorem upgradeToPqMerged_ptcWindow {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post)
    {position : Nat}
    (inside : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    (position < preset.SLOTS_PER_EPOCH.toNat →
      (post.ptcWindow (by decide)).elements[position].toList =
        (pre.ptcWindow (by decide)).elements[position].toList.take preset.PTC_SIZE_PQ.toNat) ∧
    (preset.SLOTS_PER_EPOCH.toNat ≤ position → ∃ slot,
      ptcWindowSlot preset (getCurrentEpoch pre) (position - preset.SLOTS_PER_EPOCH.toNat) =
        .ok slot ∧ computePtc post slot = .ok (post.ptcWindow (by decide)).elements[position]) := by
  obtain ⟨mid, window, midOk, windowOk, rfl⟩ := upgradeToPqMerged_redraw ok
  obtain ⟨kept, drawn⟩ := redrawUpgradePtcWindow_getElem windowOk inside
  have slot := (upgradeToPqMergedLookahead_steps midOk).choose_spec.choose_spec.2.2.2.2.1
  have epoch : getCurrentEpoch mid = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot]
  refine ⟨fun before => ?_, fun after => ?_⟩
  · show window.elements[position].toList = _
    rw [kept before]
    exact upgradeToPqMergedLookahead_ptcWindow midOk inside
  · obtain ⟨s, sOk, computed⟩ := drawn after
    -- The draw reads no committee of the window, so it is the same on the upgraded state.
    exact ⟨s, epoch ▸ sOk, computed⟩

end EthLib.Consensus
