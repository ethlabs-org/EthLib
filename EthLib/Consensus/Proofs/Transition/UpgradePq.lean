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

/-- The registrations that the upgrade keeps, as `get_validator_pq_registrations` scans them.

They are the self-registrations whose key is the derived key of no validator (spec 50179bbb9). -/
theorem upgradeValidatorRegistrations_eq_filter (pre : BeaconState preset .hegota) :
    upgradeValidatorRegistrations pre =
      (pre.validatorPqRegistrations (by decide)).data.filter fun r =>
        !isConsolidationEntry r &&
          !(pre.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
            (pqKey r.pqData) := by
  simp [upgradeValidatorRegistrations, Std.TreeSet.contains_ofList]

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
          ((pqRegisteredIndices pre).contains i) pre.validators.data[i] = .ok w ∧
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

It is withdrawable `delay` epochs after the upgrade epoch at the latest, unless it is slashed.

Nothing activates. -/
theorem upgradePqValidator_eq {v w : Validator} {epoch delay : Epoch} {registered : Bool}
    (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w = if registered then v
      else { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch :=
        if v.slashed then v.withdrawableEpoch else min v.withdrawableEpoch (epoch + delay) } := by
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
          if v.slashed then v.withdrawableEpoch else min v.withdrawableEpoch (epoch + delay) })) :=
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
    upgradePqValidator epoch delay registered (upgradeSweepThreshold preset sweepThresholds i v) =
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
theorem upgradeToPqMergedLookahead_steps {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMergedLookahead config pre = .ok post) :
    ∃ payments withdrawals,
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre {} =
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
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i sets setsOk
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
theorem upgradeToPqMerged_steps {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    ∃ payments withdrawals,
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre {} =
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

/-- The upgrade of a merged Heze state carries its exit and consolidation queues. -/
theorem upgradeToPqMerged_queues {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) := by
  replace ok := upgradeToPqMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  unfold upgradeToPqMergedLookahead at ok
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
  have frame := upgradeAttestingSets_frame setsOk
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [frame] <;> rfl

/-- The upgrade of a merged Heze state carries its consolidation queue. -/
theorem upgradeToPqMerged_consolidationQueue {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    post.consolidationBalanceToConsume (by decide) = pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) :=
  (upgradeToPqMerged_queues ok).2.2

/-- Take a successful upgrade of a merged Heze state.

It assigns the validators that `computeValidators` gives. -/
theorem upgradeToPqMerged_validators {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre {} =
      .ok post.validators.data :=
  (upgradeToPqMerged_steps ok).choose_spec.choose_spec.1

/-- A successful upgrade of a merged Heze state carries the balances. -/
theorem upgradeToPqMerged_balances {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    post.balances.data = pre.balances.data :=
  (upgradeToPqMerged_steps ok).choose_spec.choose_spec.2.2.2.1

/-- Take a successful upgrade of a merged Heze state.

It keeps the slot and header.

It gives the builders of `computeBuilders`.

Their pending payments and withdrawals are those of spec ff6b25d3e.

It keeps the latest bid but for its blob commitments, whose list it carries to the PQ type. -/
theorem upgradeToPqMerged_builderFields {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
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
theorem upgradePqValidator_bounds {v w : Validator} {epoch delay : Epoch} {registered : Bool}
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
theorem upgradeToPqMerged_validator_bounds {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) {i : Nat}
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
theorem upgradeToPqMerged_proposerLookahead {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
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
      upgradeToPqMerged config merged = .ok mid ∧ mid = post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨-, -, merged, computed, upgraded⟩ := ok
  exact ⟨merged, post, mapError_ok_iff.mp computed, upgraded, rfl⟩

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

/-! ### The steps of the merge -/

/-- The pairs that the second loop of `process_validator_pq_registrations` applies, in order.

They are the pairs of `getConsolidationTargets` whose target is compounding after the first loop,
and that pass the cap check (92a86d882, fork.md :199–207).

The list is empty when either loop fails. -/
def appliedConsolidations (pre : BeaconState preset .hegota) :
    List (ValidatorIndex × ValidatorIndex) :=
  match upgradeCredentials pre with
  | .ok (creds, thresholds) =>
    match (getConsolidationTargets creds).foldlM (applyCappedConsolidation thresholds)
        (creds, []) with
    | .ok (_, applied) => applied
    | .error _ => []
  | .error _ => []

/-- One pass of the second loop skips its pair, or applies it and appends it.

It applies the pair only when its target recorded a threshold. -/
theorem applyCappedConsolidation_ok {thresholds : Std.TreeMap Nat Gwei}
    {s s' : BeaconState preset .hegota}
    {acc acc' : List (ValidatorIndex × ValidatorIndex)} {p : ValidatorIndex × ValidatorIndex}
    (ok : applyCappedConsolidation thresholds (s, acc) p = .ok (s', acc')) :
    (s' = s ∧ acc' = acc) ∨
      (thresholds.contains p.2.toNat = true ∧ applyUpgradeConsolidation s p.1 p.2 = .ok s' ∧
        acc' = acc ++ [p]) := by
  unfold applyCappedConsolidation at ok
  dsimp only at ok
  by_cases contains : thresholds.contains p.2.toNat = true
  case neg =>
    have no : thresholds.contains p.2.toNat = false := Bool.eq_false_iff.mpr contains
    simp only [no, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at ok
    exact .inl ⟨ok.1.symm, ok.2.symm⟩
  simp only [contains, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at ok
  obtain ⟨_, -, _, -, _, -, _, -, ok⟩ := ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    exact .inl ⟨ok.1.symm, ok.2.symm⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, applied, rfl, rfl⟩ := ok
    exact .inr ⟨contains, applied, rfl⟩

/-- The second loop applies a sublist of its pairs, in order, and appends exactly those.

Each applied target recorded a threshold. -/
theorem foldlM_applyCappedConsolidation_ok {thresholds : Std.TreeMap Nat Gwei} :
    ∀ {l : List (ValidatorIndex × ValidatorIndex)} {s s' : BeaconState preset .hegota}
      {acc acc' : List (ValidatorIndex × ValidatorIndex)},
      l.foldlM (applyCappedConsolidation thresholds) (s, acc) = .ok (s', acc') →
      ∃ applied, applied.Sublist l ∧ acc' = acc ++ applied ∧
        (∀ p ∈ applied, thresholds.contains p.2.toNat = true) ∧
        applied.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) s = .ok s'
  | [], s, s', acc, acc', ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨[], .slnil, by simp, by simp, rfl⟩
  | p :: l, s, s', acc, acc', ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨m, macc⟩, step, rest⟩ := ok
    obtain ⟨applied, sub, rfl, recorded, fold⟩ := foldlM_applyCappedConsolidation_ok rest
    rcases applyCappedConsolidation_ok step with ⟨rfl, rfl⟩ | ⟨contains, moved, rfl⟩
    · exact ⟨applied, sub.cons p, rfl, recorded, fold⟩
    · refine ⟨p :: applied, sub.cons_cons p, by simp, ?_, ?_⟩
      · intro q member
        rcases List.mem_cons.mp member with rfl | later
        · exact contains
        · exact recorded q later
      · rw [List.foldlM_cons, moved]
        exact fold

/-- A successful move of one source: the target takes the source's balance.

Then the source exits at the current epoch of the state.

It has no balance and no effective balance. -/
theorem applyUpgradeConsolidation_ok {b b' : BeaconState preset .hegota}
    {source target : ValidatorIndex} (ok : applyUpgradeConsolidation b source target = .ok b') :
    ∃ d b1 b2 sv, getBalance b source = .ok d ∧ increaseBalance b target d = .ok b1 ∧
      b1.setBalance source 0 = .ok b2 ∧ getValidator b2 source = .ok sv ∧
      b2.setValidator source
        { sv with
          effectiveBalance := 0
          exitEpoch := getCurrentEpoch b
          withdrawableEpoch := getCurrentEpoch b } = .ok b' := by
  unfold applyUpgradeConsolidation at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨epoch, epochOk, d, dOk, b1, inc, b2, zero, sv, svOk, set⟩ := ok
  have epochEq : epoch = getCurrentEpoch b := by
    simp only [liftArith, mapError_ok_iff, Uint64.divChecked] at epochOk
    split at epochOk
    · cases epochOk
    · cases epochOk
      rfl
  subst epochEq
  exact ⟨d, b1, b2, sv, dOk, inc, zero, svOk, set⟩

/-- A move of one source keeps the slot. -/
theorem applyUpgradeConsolidation_slot {b b' : BeaconState preset .hegota}
    {source target : ValidatorIndex} (ok : applyUpgradeConsolidation b source target = .ok b') :
    b'.slot = b.slot := by
  obtain ⟨_, _, _, _, -, inc, zero, -, set⟩ := applyUpgradeConsolidation_ok ok
  obtain ⟨_, set'⟩ := increaseBalance_ok inc
  obtain ⟨_, rfl⟩ := setBalance_ok set'
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-- An invariant of the moves of the merge: each move, from a state at the slot of `pre`, keeps it.

The source exits at the current epoch of `pre`. -/
theorem applyUpgradeConsolidations_invariant {pre first : BeaconState preset .hegota}
    {targetOf : List (ValidatorIndex × ValidatorIndex)} (P : BeaconState preset .hegota → Prop)
    (step : ∀ b source target d b1 b2 sv b', (source, target) ∈ targetOf → b.slot = pre.slot →
      P b → getBalance b source = .ok d → increaseBalance b target d = .ok b1 →
      b1.setBalance source 0 = .ok b2 → getValidator b2 source = .ok sv →
      b2.setValidator source
        { sv with
          effectiveBalance := 0
          exitEpoch := getCurrentEpoch pre
          withdrawableEpoch := getCurrentEpoch pre } = .ok b' → P b')
    (start : P pre)
    (fold : targetOf.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) pre = .ok first) :
    P first ∧ first.slot = pre.slot := by
  refine foldlM_ok_invariant_of_mem (fun b => P b ∧ b.slot = pre.slot) ?_ ⟨start, rfl⟩ fold
  intro b ⟨source, target⟩ b' member ⟨held, slot⟩ moved
  obtain ⟨d, b1, b2, sv, dOk, inc, zero, svOk, set⟩ := applyUpgradeConsolidation_ok moved
  have epoch : getCurrentEpoch b = getCurrentEpoch pre := by simp only [getCurrentEpoch, slot]
  rw [epoch] at set
  exact ⟨step b source target d b1 b2 sv b' member slot held dOk inc zero svOk set,
    (applyUpgradeConsolidation_slot moved).trans slot⟩

/-- What the second loop of `process_validator_pq_registrations` writes over a validator.

It keeps every field but the credentials and the effective balance.

The first byte of the credentials stays, or turns `0x01` into `0x02`, and bytes 3 to 31 stay. -/
def RegistrationWrite (v w : Validator) : Prop :=
  w = { v with
    withdrawalCredentials := w.withdrawalCredentials
    effectiveBalance := w.effectiveBalance } ∧
  (w.withdrawalCredentials[0] = v.withdrawalCredentials[0] ∨
    (v.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
      w.withdrawalCredentials[0] = COMPOUNDING_WITHDRAWAL_PREFIX[0])) ∧
  ∀ j (h : j < 32), 3 ≤ j → w.withdrawalCredentials[j] = v.withdrawalCredentials[j]

/-- The switch to compounding credentials keeps every byte after the first. -/
theorem upgradeCompoundingCredentials_bytes (v : Validator) (j : Nat) (h : j < 32) (one : 1 ≤ j) :
    (upgradeCompoundingCredentials v).withdrawalCredentials[j] = v.withdrawalCredentials[j] := by
  unfold upgradeCompoundingCredentials
  split
  · exact Vector.getElem_set_ne (by decide) h (by omega)
  · rfl

/-- Storing a maximum keeps every byte but bytes 1 and 2. -/
theorem setMaxEffectiveBalance_bytes (v : Validator) (m : Gwei) (j : Nat) (h : j < 32)
    (three : 3 ≤ j) :
    (setMaxEffectiveBalance preset v m).withdrawalCredentials[j] = v.withdrawalCredentials[j] := by
  simp only [setMaxEffectiveBalance]
  rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]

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

/-- Storing a maximum writes bytes 1 and 2 of the credentials only. -/
theorem storeUpgradeMaxEffectiveBalance_ok {v w : Validator} {m : Gwei}
    (ok : storeUpgradeMaxEffectiveBalance preset v m = .ok w) :
    w = setMaxEffectiveBalance preset v m ∧
      (m / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 16 := by
  unfold storeUpgradeMaxEffectiveBalance at ok
  by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
  · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  by_cases big : 2 ^ 16 ≤ (m / preset.EFFECTIVE_BALANCE_INCREMENT).toNat
  · rw [UInt64.toNat_div] at big
    simp [zero, big, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  have small := Nat.lt_of_not_le big
  rw [UInt64.toNat_div] at big
  simp [zero, big, pure, Except.pure] at ok
  exact ⟨ok.symm, small⟩

/-- Storing a maximum keeps every field but the credentials, and their first byte. -/
theorem setMaxEffectiveBalance_write (v : Validator) (m : Gwei) :
    setMaxEffectiveBalance preset v m =
        { v with withdrawalCredentials := (setMaxEffectiveBalance preset v m).withdrawalCredentials } ∧
      (setMaxEffectiveBalance preset v m).withdrawalCredentials[0] = v.withdrawalCredentials[0] := by
  refine ⟨rfl, ?_⟩
  simp only [setMaxEffectiveBalance]
  rw [Vector.getElem_set_ne _ _ (by decide), Vector.getElem_set_ne _ _ (by decide)]

/-- Storing a maximum keeps the compounding test. -/
theorem compounding_setMaxEffectiveBalance (v : Validator) (m : Gwei) :
    hasCompoundingWithdrawalCredential (setMaxEffectiveBalance preset v m) =
      hasCompoundingWithdrawalCredential v := by
  simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
    (setMaxEffectiveBalance_write v m).2]

/-- The cap of the loop over the validators for a registered compounding validator (fork.md
:212–215).

It is the threshold, or the balance in whole increments up to `MAX_EFFECTIVE_BALANCE_PQ` when the
threshold is more than one increment below the balance. -/
def raisedThreshold (preset : Preset) (threshold balance : Gwei) : Gwei :=
  if threshold.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat < balance.toNat then
    min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE_PQ
  else threshold

/-- A successful pass of the third loop at position `i` (92a86d882, fork.md :209–224).

It reads the validator, then leaves the state as it was, or clears the stored cap of a compounding
validator without a threshold, or writes a compounding one with a threshold. -/
theorem upgradeValidatorStep_ok {targets : List ValidatorIndex}
    {thresholds : Std.TreeMap Nat Gwei} {b b' : BeaconState preset .hegota} {i : Nat}
    (ok : upgradeValidatorStep targets thresholds b i = .ok b') :
    ∃ v, getValidator b i.toUInt64 = .ok v ∧
      ((hasCompoundingWithdrawalCredential v = false ∧ b' = b) ∨
        (hasCompoundingWithdrawalCredential v = true ∧ thresholds[i.toUInt64.toNat]? = none ∧
          b.setValidator i.toUInt64 (setMaxEffectiveBalance preset v 0) = .ok b') ∨
        ∃ t bal, hasCompoundingWithdrawalCredential v = true ∧
          thresholds[i.toUInt64.toNat]? = some t ∧ getBalance b i.toUInt64 = .ok bal ∧
          (raisedThreshold preset t bal / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 16 ∧
          b.setValidator i.toUInt64
            { setMaxEffectiveBalance preset v (raisedThreshold preset t bal) with
              effectiveBalance := min
                (if i.toUInt64 ∈ targets then bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT
                else v.effectiveBalance) (raisedThreshold preset t bal) } = .ok b') := by
  unfold upgradeValidatorStep at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨v, vOk, ok⟩ := ok
  refine ⟨v, vOk, ?_⟩
  split at ok
  · rename_i notCompounding
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    exact .inl ⟨by simpa using notCompounding, ok.symm⟩
  rename_i compounding
  have comp : hasCompoundingWithdrawalCredential v = true := by simpa using compounding
  split at ok
  · rename_i none
    simp only [bind_ok_iff] at ok
    obtain ⟨c, cOk, set⟩ := ok
    obtain ⟨rfl, -⟩ := storeUpgradeMaxEffectiveBalance_ok cOk
    exact .inr (.inl ⟨comp, none, set⟩)
  · rename_i t some
    simp only [bind_ok_iff] at ok
    obtain ⟨bal, balOk, ok⟩ := ok
    by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
    · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
    simp only [zero, ↓reduceIte, bind_ok_iff] at ok
    obtain ⟨raised, raisedOk, c, cOk, set⟩ := ok
    have sum : raised.toNat = t.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
      simp only [liftArith, Except.mapError, Uint64.addChecked] at raisedOk
      split at raisedOk
      · cases raisedOk
      · rename_i fits
        simp only [Except.ok.injEq] at raisedOk
        subst raisedOk
        split at fits
        · rename_i lt
          simp only [Except.ok.injEq] at fits
          subst fits
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt lt]
        · cases fits
    have raisedEq : (if raised < bal then
        min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE_PQ
        else t) = raisedThreshold preset t bal := by
      unfold raisedThreshold
      by_cases lt : raised < bal
      · have above : t.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat < bal.toNat := by
          rw [← sum]; exact UInt64.lt_iff_toNat_lt.mp lt
        simp only [lt, above, ↓reduceIte]
      · have below : ¬ t.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat < bal.toNat := by
          rw [← sum]; exact fun h => lt (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [lt, below, ↓reduceIte]
    rw [raisedEq] at cOk set
    obtain ⟨rfl, fits⟩ := storeUpgradeMaxEffectiveBalance_ok cOk
    refine .inr (.inr ⟨t, bal, comp, some, balOk, fits, ?_⟩)
    have eb : (setMaxEffectiveBalance preset v (raisedThreshold preset t bal)).effectiveBalance =
        v.effectiveBalance := rfl
    simpa [List.contains_iff_mem, eb] using set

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
theorem upgradeThresholdMax_le
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA ∧
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    {raw : UInt16} {v : Validator} {t : Gwei} (ok : upgradeThresholdMax preset raw v = .ok t) :
    t ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  unfold upgradeThresholdMax at ok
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
theorem le_upgradeThresholdMax
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {raw : UInt16} {v : Validator} {t : Gwei} (ok : upgradeThresholdMax preset raw v = .ok t) :
    preset.MIN_ACTIVATION_BALANCE ≤ t := by
  unfold upgradeThresholdMax at ok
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
theorem upgradeThresholdMax_aligned (aligned : MaxEffectiveBalancesAligned preset)
    {raw : UInt16} {v : Validator} {t : Gwei} (ok : upgradeThresholdMax preset raw v = .ok t) :
    t % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  unfold upgradeThresholdMax at ok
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

/-- The raised cap is at most `MAX_EFFECTIVE_BALANCE_PQ` when the threshold is. -/
theorem raisedThreshold_le {t : Gwei} (le : t ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) (bal : Gwei) :
    raisedThreshold preset t bal ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  unfold raisedThreshold
  split
  · exact uint64_min_le_right' _ _
  · exact le

/-- The raised cap is at least the threshold, when the threshold is at most `MAX_EFFECTIVE_BALANCE_PQ`
and the increment is positive. -/
theorem le_raisedThreshold {t : Gwei} (le : t ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) (bal : Gwei) :
    t ≤ raisedThreshold preset t bal := by
  unfold raisedThreshold
  split
  · rename_i above
    have pos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
      have : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≠ 0 := fun h =>
        positive (UInt64.toNat_inj.mp (by simpa using h))
      omega
    have small := Nat.mod_lt bal.toNat pos
    have leNat := UInt64.le_iff_toNat_le.mp le
    apply UInt64.le_iff_toNat_le.mpr
    rw [uint64_toNat_min, Base.Uint64.toNat_sub_mod]
    omega
  · exact UInt64.le_refl _

/-- The raised cap is a whole number of increments when the threshold and the PQ cap are. -/
theorem raisedThreshold_aligned {t : Gwei} (aligned : t % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (pq : preset.MAX_EFFECTIVE_BALANCE_PQ % preset.EFFECTIVE_BALANCE_INCREMENT = 0) (bal : Gwei) :
    raisedThreshold preset t bal % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  unfold raisedThreshold
  split
  · rw [UInt64.min_def]
    split
    · have le : bal % preset.EFFECTIVE_BALANCE_INCREMENT ≤ bal := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
        exact Nat.mod_le _ _
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_mod]
      simp [Nat.sub_mod_eq_zero_of_mod_eq]
    · exact pq
  · exact aligned

/-- A write of a validator that keeps its key keeps the registrations that the upgrade keeps. -/
theorem upgradeValidatorRegistrations_setValidator {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {v w : Validator} (found : getValidator s i = .ok v)
    (set : s.setValidator i w = .ok t) (key : w.pubkey = v.pubkey) :
    upgradeValidatorRegistrations t = upgradeValidatorRegistrations s := by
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
  rw [upgradeValidatorRegistrations_eq_filter, upgradeValidatorRegistrations_eq_filter, legacy]
  rfl

/-- The thresholds that the first loop records, by position.

Each belongs to a self-registration of `registered` at its position, and comes from a sweep
threshold, or the Heze maximum of the validator. -/
def ThresholdsOk (preset : Preset) (registered : Array ValidatorPQRegistration)
    (thresholds : Std.TreeMap Nat Gwei) : Prop :=
  ∀ i t, thresholds[i]? = some t → (∃ r ∈ registered, r.validatorIndex.toNat = i) ∧
    ∃ raw v, upgradeThresholdMax preset raw v = .ok t

/-- What one write of the first or third loop does to a validator `v`, giving `w`.

It keeps the effective balance, or caps it, or caps a target's balance in whole increments.

Each cap `m` is at most `MAX_EFFECTIVE_BALANCE_PQ` with ordered caps, and aligned with aligned
caps.

The index holds a self-registration of `registered`, or the write clears the stored cap of a
compounding validator. -/
def ThresholdWrite (targets : List ValidatorIndex) (registered : Array ValidatorPQRegistration)
    (b : BeaconState preset .hegota) (i : ValidatorIndex) (v w : Validator) : Prop :=
  RegistrationWrite v w ∧
    (w.effectiveBalance = v.effectiveBalance ∨
      ∃ m, (preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA ∧
          preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_PQ →
          m ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) ∧
        (MaxEffectiveBalancesAligned preset → m % preset.EFFECTIVE_BALANCE_INCREMENT = 0) ∧
        ((i ∉ targets ∧ w.effectiveBalance = min v.effectiveBalance m) ∨
          (i ∈ targets ∧ ∃ bal, getBalance b i = .ok bal ∧
            w.effectiveBalance = min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) m))) ∧
    ((∃ r ∈ registered, r.validatorIndex = i) ∨
      (hasCompoundingWithdrawalCredential v = true ∧ w = setMaxEffectiveBalance preset v 0))

/-- One write of the third loop is a `ThresholdWrite`. -/
theorem upgradeValidatorStep_write {targets : List ValidatorIndex}
    {registered : Array ValidatorPQRegistration} {thresholds : Std.TreeMap Nat Gwei}
    (good : ThresholdsOk preset registered thresholds) {b b' : BeaconState preset .hegota} {i : Nat}
    (ok : upgradeValidatorStep targets thresholds b i = .ok b') :
    b' = b ∨ ∃ v w, getValidator b i.toUInt64 = .ok v ∧
      b.setValidator i.toUInt64 w = .ok b' ∧ ThresholdWrite targets registered b i.toUInt64 v w := by
  obtain ⟨v, vOk, ⟨-, same⟩ | ⟨comp, -, set⟩ | ⟨t, bal, comp, some, balOk, -, set⟩⟩ :=
    upgradeValidatorStep_ok ok
  · exact .inl same
  · obtain ⟨wEq, byte⟩ := setMaxEffectiveBalance_write (preset := preset) v 0
    exact .inr ⟨v, _, vOk, set, ⟨⟨by rw [wEq], .inl byte, setMaxEffectiveBalance_bytes v 0⟩,
      .inl rfl, .inr ⟨comp, rfl⟩⟩⟩
  · obtain ⟨⟨r, rIn, named⟩, raw, u, tOk⟩ := good _ t some
    obtain ⟨sEq, sByte⟩ := setMaxEffectiveBalance_write (preset := preset) v
      (raisedThreshold preset t bal)
    refine .inr ⟨v, _, vOk, set, ⟨⟨by rw [sEq], .inl sByte, setMaxEffectiveBalance_bytes v _⟩, .inr ⟨raisedThreshold preset t bal,
      fun ordered => raisedThreshold_le (upgradeThresholdMax_le ordered tOk) bal,
      fun aligned => raisedThreshold_aligned (upgradeThresholdMax_aligned aligned tOk)
        aligned.2.2.2 bal, ?_⟩, .inl ⟨r, rIn, UInt64.toNat_inj.mp named⟩⟩⟩
    by_cases target : i.toUInt64 ∈ targets
    · exact .inr ⟨target, bal, balOk, by simp [target]⟩
    · exact .inl ⟨target, by simp [target]⟩

/-- An invariant of the third loop: each write of a validator keeps it. -/
theorem registrationPass_invariant {targets : List ValidatorIndex}
    {registered : Array ValidatorPQRegistration} {thresholds : Std.TreeMap Nat Gwei}
    (good : ThresholdsOk preset registered thresholds)
    {first second : BeaconState preset .hegota} (P : BeaconState preset .hegota → Prop)
    (step : ∀ b i v w b', b.slot = first.slot → P b →
      getValidator b i = .ok v → b.setValidator i w = .ok b' →
      ThresholdWrite targets registered b i v w → P b')
    (start : P first) (fold : registrationPass targets thresholds first = .ok second) :
    P second ∧ second.slot = first.slot := by
  unfold registrationPass at fold
  refine foldlM_ok_invariant (fun b => P b ∧ b.slot = first.slot) ?_ ⟨start, rfl⟩ fold
  intro b i b' ⟨held, slot⟩ written
  obtain same | ⟨v, w, vOk, set, write⟩ := upgradeValidatorStep_write good written
  · rw [same]; exact ⟨held, slot⟩
  refine ⟨step b _ v w b' slot held vOk set write, ?_⟩
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact slot

/-- The third loop only writes validators: a property that every such write keeps holds after it. -/
theorem registrationPass_writes {targets : List ValidatorIndex} {thresholds : Std.TreeMap Nat Gwei}
    {first second : BeaconState preset .hegota} (P : BeaconState preset .hegota → Prop)
    (step : ∀ b i w b', P b → b.setValidator i w = .ok b' → P b')
    (start : P first) (fold : registrationPass targets thresholds first = .ok second) : P second := by
  unfold registrationPass at fold
  refine foldlM_ok_invariant P ?_ start fold
  intro b i b' held written
  obtain ⟨v, -, ⟨-, same⟩ | ⟨-, -, set⟩ | ⟨_, _, -, -, -, -, set⟩⟩ :=
    upgradeValidatorStep_ok written
  · rw [same]; exact held
  · exact step _ _ _ _ held set
  · exact step _ _ _ _ held set

/-- A successful pass of the first loop for one registration (92a86d882, fork.md :184–197).

It reads the validator and its threshold, then keeps a `0x01` validator at `MIN_ACTIVATION_BALANCE`,
or switches `0x01` to `0x02` and records the threshold of a compounding validator. -/
theorem upgradeCredentialsStep_ok {s s' : BeaconState preset .hegota}
    {th th' : Std.TreeMap Nat Gwei} {r : ValidatorPQRegistration}
    (ok : upgradeCredentialsStep (s, th) r = .ok (s', th')) :
    ∃ v t, getValidator s r.validatorIndex = .ok v ∧
      upgradeThresholdMax preset r.sweepThreshold v = .ok t ∧
      ((hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true ∧
          s' = s ∧ th' = th) ∨
        (¬ (hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true) ∧
          (hasEth1WithdrawalCredential v = true →
            s.setValidator r.validatorIndex (upgradeCompoundingCredentials v) = .ok s') ∧
          (hasEth1WithdrawalCredential v = false → s' = s) ∧
          th' = if hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) then
            th.insert r.validatorIndex.toNat t else th)) := by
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

/-- An invariant of the first loop: each switch of credentials keeps it.

The loop records only thresholds of the self-registrations that the upgrade keeps. -/
theorem upgradeCredentials_invariant {targets : List ValidatorIndex}
    {pre creds : BeaconState preset .hegota} {thresholds : Std.TreeMap Nat Gwei}
    (P : BeaconState preset .hegota → Prop)
    (step : ∀ b i v w b', b.slot = pre.slot → P b →
      getValidator b i = .ok v → b.setValidator i w = .ok b' →
      ThresholdWrite targets (upgradeValidatorRegistrations pre) b i v w → P b')
    (start : P pre) (ok : upgradeCredentials pre = .ok (creds, thresholds)) :
    P creds ∧ creds.slot = pre.slot ∧ ThresholdsOk preset (upgradeValidatorRegistrations pre) thresholds := by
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
            ⟨⟨by rw [uEq], uByte, fun j h three => upgradeCompoundingCredentials_bytes v j h
              (by omega)⟩, .inl (by rw [uEq]), .inl ⟨r, rIn, rfl⟩⟩, ?_⟩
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
          exact ⟨⟨r, rIn, same⟩, _, _, tOk⟩
        · exact good j u found
      · exact good j u found)
    ?_ ok
  refine ⟨start, rfl, fun j u found => ?_⟩
  rw [Std.TreeMap.getElem?_emptyc] at found
  cases found

/-- The first loop writes only credentials: it keeps the registrations, the keys, the balances,
the size of the registry and the slot, so the pairs of `get_consolidation_targets`. -/
theorem upgradeCredentials_frame {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds)) :
    creds.validatorPqRegistrations = pre.validatorPqRegistrations ∧
      upgradeValidatorRegistrations creds = upgradeValidatorRegistrations pre ∧
      getConsolidationTargets creds = getConsolidationTargets pre ∧
      creds.validators.data.size = pre.validators.data.size ∧ creds.balances = pre.balances ∧
      creds.slot = pre.slot := by
  obtain ⟨⟨regs, keys, size, bal⟩, slot, -⟩ := upgradeCredentials_invariant (targets := [])
    (fun b => b.validatorPqRegistrations = pre.validatorPqRegistrations ∧
      upgradeValidatorRegistrations b = upgradeValidatorRegistrations pre ∧
      b.validators.data.size = pre.validators.data.size ∧ b.balances = pre.balances)
    (fun b i v w b' _ ⟨regs, keys, size, bal⟩ vOk set ⟨⟨wEq, _⟩, _⟩ => by
      have keys' := upgradeValidatorRegistrations_setValidator vOk set (by rw [wEq])
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact ⟨regs, keys'.trans keys, by simp [BeaconState.putValidator, size], bal⟩)
    ⟨rfl, rfl, rfl, rfl⟩ ok
  refine ⟨regs, keys, ?_, size, bal, slot⟩
  unfold getConsolidationTargets
  rw [keys, regs]

/-- The applied pairs are a sublist of the pairs of `getConsolidationTargets`. -/
theorem appliedConsolidations_sublist (pre : BeaconState preset .hegota) :
    (appliedConsolidations pre).Sublist (getConsolidationTargets pre) := by
  unfold appliedConsolidations
  split
  · rename_i creds thresholds credsOk
    rw [← (upgradeCredentials_frame credsOk).2.2.1]
    split
    · rename_i fold
      obtain ⟨applied, sub, rfl, -, -⟩ := foldlM_applyCappedConsolidation_ok fold
      simpa using sub
    · exact List.nil_sublist _
  · exact List.nil_sublist _

/-- A successful `process_validator_pq_registrations` runs its three loops.

The first switches credentials and records the thresholds, which `ThresholdsOk` describes.

The second moves each applied source's balance, and the third writes the validators.

Only the applied targets count as targets. -/
theorem mergeConsolidationRegistrations_ok {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    ∃ creds thresholds first,
      upgradeCredentials pre = .ok (creds, thresholds) ∧
      (appliedConsolidations pre).Sublist (getConsolidationTargets pre) ∧
      (appliedConsolidations pre).foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) creds =
        .ok first ∧
      registrationPass ((appliedConsolidations pre).map (·.2)) thresholds first = .ok merged := by
  unfold mergeConsolidationRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨⟨creds, thresholds⟩, credsOk, ⟨first, applied⟩, firstFold, secondFold⟩ := ok
  have named : appliedConsolidations pre = applied := by
    simp only [appliedConsolidations, credsOk, firstFold]
  obtain ⟨applied', -, rfl, -, moved⟩ := foldlM_applyCappedConsolidation_ok firstFold
  refine ⟨creds, thresholds, first, credsOk, appliedConsolidations_sublist pre, ?_, ?_⟩
  · rw [named]; simpa using moved
  · rw [named]; simpa using secondFold

/-- An invariant of the three loops: each write of a validator and each move of a source keep it.

The writes of the first and third loops are `ThresholdWrite`s with the applied targets. -/
theorem mergeConsolidationRegistrations_invariant {pre merged : BeaconState preset .hegota}
    (P : BeaconState preset .hegota → Prop)
    (write : ∀ b i v w b', b.slot = pre.slot → P b →
      getValidator b i = .ok v → b.setValidator i w = .ok b' →
      ThresholdWrite ((appliedConsolidations pre).map (·.2)) (upgradeValidatorRegistrations pre)
        b i v w → P b')
    (move : ∀ b source target d b1 b2 sv b', (source, target) ∈ appliedConsolidations pre →
      b.slot = pre.slot → P b → getBalance b source = .ok d → increaseBalance b target d = .ok b1 →
      b1.setBalance source 0 = .ok b2 → getValidator b2 source = .ok sv →
      b2.setValidator source
        { sv with
          effectiveBalance := 0
          exitEpoch := getCurrentEpoch pre
          withdrawableEpoch := getCurrentEpoch pre } = .ok b' → P b')
    (start : P pre) (ok : mergeConsolidationRegistrations pre = .ok merged) :
    P merged ∧ merged.slot = pre.slot := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, secondFold⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨held, credsSlot, good⟩ := upgradeCredentials_invariant P write start credsOk
  have epoch : getCurrentEpoch creds = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, credsSlot]
  obtain ⟨held, firstSlot⟩ := applyUpgradeConsolidations_invariant P
    (fun b source target d b1 b2 sv b' member slot held dOk inc zero svOk set =>
      move b source target d b1 b2 sv b' member (slot.trans credsSlot) held dOk inc zero svOk
        (by rw [← epoch]; exact set)) held firstFold
  obtain ⟨held, mergedSlot⟩ := registrationPass_invariant good P
    (fun b i v w b' slot held vOk set written =>
      write b i v w b' (slot.trans (firstSlot.trans credsSlot)) held vOk set written) held
    secondFold
  exact ⟨held, mergedSlot.trans (firstSlot.trans credsSlot)⟩

/-- Each applied target recorded a threshold in the first loop. -/
theorem appliedConsolidations_recorded {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (credsOk : upgradeCredentials pre = .ok (creds, thresholds)) :
    ∀ p ∈ appliedConsolidations pre, thresholds.contains p.2.toNat = true := by
  unfold appliedConsolidations
  simp only [credsOk]
  split
  · rename_i fold
    obtain ⟨applied, -, rfl, recorded, -⟩ := foldlM_applyCappedConsolidation_ok fold
    simpa using recorded
  · simp

/-- `target_of[source] = target` keeps each other pair and adds the new one. -/
theorem mem_setConsolidationTarget {targetOf : List (ValidatorIndex × ValidatorIndex)}
    {source target : ValidatorIndex} {p : ValidatorIndex × ValidatorIndex}
    (member : p ∈ setConsolidationTarget targetOf source target) :
    p ∈ targetOf ∨ p = (source, target) := by
  unfold setConsolidationTarget at member
  split at member
  · obtain ⟨q, inT, rfl⟩ := List.mem_map.mp member
    split
    · exact .inr rfl
    · exact .inl inT
  · rcases List.mem_append.mp member with old | new
    · exact .inl old
    · exact .inr (List.mem_singleton.mp new)

/-- Each pair of `get_consolidation_targets` comes from a stored consolidation entry of its source.

Its target holds a self-registration that the upgrade keeps (6f8de97e2, fork.md :91–105). -/
theorem getConsolidationTargets_mem {pre : BeaconState preset .hegota}
    {targetOf : List (ValidatorIndex × ValidatorIndex)}
    (ok : getConsolidationTargets pre = targetOf) :
    ∀ p ∈ targetOf, ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      isConsolidationEntry r = true ∧ r.validatorIndex = p.1 ∧ r.targetIndex = p.2 ∧
      ∃ t ∈ upgradeValidatorRegistrations pre, t.validatorIndex = p.2 := by
  subst ok
  unfold getConsolidationTargets
  rw [← Array.foldl_toList]
  let Q := fun p : ValidatorIndex × ValidatorIndex =>
    ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      isConsolidationEntry r = true ∧ r.validatorIndex = p.1 ∧ r.targetIndex = p.2 ∧
      ∃ t ∈ upgradeValidatorRegistrations pre, t.validatorIndex = p.2
  suffices each : ∀ (l : List ValidatorPQRegistration) acc,
      (∀ r ∈ l, r ∈ (pre.validatorPqRegistrations (by decide)).data) →
      (∀ p ∈ acc, Q p) →
      ∀ p ∈ l.foldl (consolidationTargetStep (upgradeValidatorRegistrations pre)) acc, Q p from
    each _ [] (fun r member => Array.mem_toList_iff.mp member) (by simp)
  intro l
  induction l with
  | nil => intro acc _ held; exact held
  | cons r rest ih =>
    intro acc within held
    simp only [List.foldl_cons]
    refine ih _ (fun x member => within x (List.mem_cons_of_mem r member)) ?_
    intro p member
    unfold consolidationTargetStep at member
    split at member
    · exact held p member
    rename_i entry
    have entry : isConsolidationEntry r = true := by
      revert entry; cases isConsolidationEntry r <;> simp
    split at member
    · rename_i registered
      rcases mem_setConsolidationTarget member with old | rfl
      · exact held p old
      · obtain ⟨t, tIn, tNamed⟩ := Array.any_eq_true'.mp registered
        exact ⟨r, within r List.mem_cons_self, entry, rfl, rfl, t, tIn, by simpa using tNamed⟩
    · exact held p member

/-- The merge of consolidation entries keeps the slot, the block header and the latest bid.

It also keeps the builders and their payments and withdrawals. -/
theorem mergeConsolidationRegistrations_frame {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) : MergeFrame merged pre := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, secondFold⟩ :=
    mergeConsolidationRegistrations_ok ok
  have zero := upgradeCredentials_invariant (targets := [])
    (fun b => MergeFrame b pre)
    (fun _ _ _ _ _ _ frame _ set _ => mergeFrame_trans (mergeFrame_setValidator set) frame)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ credsOk
  have one : MergeFrame first pre := by
    refine (applyUpgradeConsolidations_invariant (fun b => MergeFrame b pre) ?_
      zero.1 firstFold).1
    intro b _ _ _ _ _ _ _ _ _ frame _ inc zero _ set
    exact mergeFrame_trans (mergeFrame_setValidator set)
      (mergeFrame_trans (mergeFrame_setBalance zero)
        (mergeFrame_trans (mergeFrame_increaseBalance inc) frame))
  have two : MergeFrame merged first :=
    (registrationPass_invariant zero.2.2 (fun b => MergeFrame b first)
      (fun _ _ _ _ _ _ frame _ set _ => mergeFrame_trans (mergeFrame_setValidator set) frame)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ secondFold).1
  exact mergeFrame_trans two one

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
    computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY merged {} =
      .ok post.validators.data := by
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

/-- With no registration, `process_validator_pq_registrations` switches no credentials and applies
no consolidation.

It still runs the third loop, which from 6f8de97e2 clears the stored cap of each compounding
validator, so it can change the state. -/
theorem mergeConsolidationRegistrations_eq_self {pre : BeaconState preset .hegota}
    (none : (pre.validatorPqRegistrations (by decide)).data = #[]) :
    mergeConsolidationRegistrations pre = registrationPass [] ∅ pre := by
  have targets : getConsolidationTargets pre = [] := by
    simp [getConsolidationTargets, none]
  have kept : upgradeValidatorRegistrations pre = #[] := by
    simp [upgradeValidatorRegistrations, none]
  unfold mergeConsolidationRegistrations upgradeCredentials
  simp [targets, kept, pure, Except.pure, bind, Except.bind]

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
  simp only [pure, Except.pure, bind, Except.bind] at upgraded
  split at upgraded
  · cases upgraded
  rename_i sets setsOk
  rw [liftAccessor, mapError_ok_iff] at setsOk
  have next := upgradeAttestingSets_next setsOk
  simpa [getCurrentEpoch, slot] using next


/-- The upgrade of a merged Heze state rewrites its pending deposits with `computePendingDeposits`.

It reads the keys of the validators after the upgrade from `pre`. -/
theorem upgradeToPqMerged_pendingDeposits {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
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

/-- The upgrade of a merged Heze state keeps the amount of each pending deposit that it keeps.

It keeps those that `keptAtPqUpgrade` selects, in order, and rewrites only their keys. -/
theorem upgradeToPqMerged_pendingAmounts {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    (post.pendingDeposits (by decide)).data.toList.map (·.amount) =
      ((pre.pendingDeposits (by decide)).data.toList.filter (keptAtPqUpgrade pre)).map
        (·.amount) := by
  rw [upgradeToPqMerged_pendingDeposits ok, computePendingDeposits]
  have kept := congrArg
    (List.map fun t : Bytes32 × Gwei × Cryptography.Bls.BLSSignature × Slot => t.2.1)
    (computePendingDepositsWith_kept (upgradePqDataMap pre) pre)
  simpa only [List.map_map, Function.comp_def] using kept

/-- After the upgrade, a validator's 48-byte key is the request form of its XMSS key. -/
theorem upgradeToPqMerged_pubkey {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) {i : Nat}
    (inside : i < post.validators.data.size) :
    post.validators.data[i].pubkey = requestPubkey post.validators.data[i].xmssPubkey := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPqMerged_validators ok)
  obtain ⟨w, -, eq⟩ := each i (size ▸ inside) inside
  rw [eq]
  rfl

/-- The key that `computePendingDeposits` reads from `pre` at an index is the upgraded key there.

It is the 48-byte key of the validator at that index after the upgrade, which the spec reads. -/
theorem upgradeToPqMerged_pendingKey {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) {i : Nat}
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
theorem upgradeToPqMergedLookahead_ptcWindow {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMergedLookahead config pre = .ok post)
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
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i sets setsOk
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
theorem upgradeToPqMerged_ptcWindow {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post)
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
