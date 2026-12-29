module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.UpgradeAttestingSets
import Std.Data.TreeSet.Lemmas
import Std.Data.TreeMap.Lemmas

/-!
# Validators at the Heze to Izar boundary

The registry keeps its indices, credentials, effective balances and slashing flags.

Each validator takes the XMSS key and VRF root that `compute_validators` assigns.

At spec ff6b25d3e a registered validator is unchanged and an unregistered one exits.

There the builders, their payments and withdrawals follow `computeBuilders` and its two companions.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- The registrations that the upgrade keeps, as `get_validator_pq_registrations` scans them.

They are the self-registrations whose key is the derived key of no validator. -/
theorem getValidatorPqRegistrations_eq_filter (pre : BeaconState preset .hegota) :
    getValidatorPqRegistrations pre =
      (pre.validatorPqRegistrations (by decide)).data.filter fun r =>
        r.targetIndex == r.validatorIndex &&
          !(pre.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
            (pqKey r.pqData) := by
  simp [getValidatorPqRegistrations, Std.TreeSet.contains_ofList]

/-- A fold of first positions from `start` adds the first position of each key that it lacks. -/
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
theorem computePendingDepositsWith_eq_scan (data : Std.TreeMap Nat (PQData))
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

/-- Whether the upgrade to Izar keeps a pending deposit of the Heze state.

It keeps a deposit for a validator of the state, and a deposit that names a legacy key. -/
def keptAtPqUpgrade (pre : BeaconState preset .hegota) (deposit : PendingDeposit) : Bool :=
  pre.validators.data.any (·.pubkey == deposit.pubkey) || isLegacyPubkey deposit.pubkey.bytes

/-- The upgrade keeps, in order, the deposits that `keptAtPqUpgrade` selects.

Each keeps its credentials, amount, signature and slot; only its key may change. -/
theorem computePendingDepositsWith_kept (data : Std.TreeMap Nat (PQData))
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
  suffices step : ∀ (l : List ValidatorPQRegistration) (m : Std.TreeMap Nat (PQData)),
      (l.foldl (fun data r => data.insert r.validatorIndex.toNat r.pqData) m)[index]? =
        ((l.reverse.find? (·.validatorIndex.toNat == index)).map (·.pqData)).or m[index]? by
    simpa [← Array.foldl_toList] using step (getValidatorPqRegistrations pre).toList {}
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
  suffices step : ∀ (l : List ValidatorPQRegistration) (m : Std.TreeMap Nat (PQData))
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

It holds the keys that `compute_validators` gives it. -/
theorem computeValidators_spec {pre : BeaconState preset .hegota} {out : Array Validator}
    (ok : computeValidators delay pre = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (i : Nat) (hi : i < pre.validators.data.size) (ho : i < out.size), ∃ w,
        upgradePqValidator (getCurrentEpoch pre) delay
          ((pqRegisteredIndices pre).contains i) pre.validators.data[i] = .ok w ∧
        out[i] = upgradePqKeys (upgradePqData pre i) w := by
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

/-- The keys are the only fields that `upgradePqKeys` writes. -/
@[simp] theorem upgradePqKeys_withdrawalCredentials (data : Option (PQData))
    (v : Validator) : (upgradePqKeys data v).withdrawalCredentials = v.withdrawalCredentials := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_effectiveBalance (data : Option (PQData)) (v : Validator) :
    (upgradePqKeys data v).effectiveBalance = v.effectiveBalance := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_slashed (data : Option (PQData)) (v : Validator) :
    (upgradePqKeys data v).slashed = v.slashed := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_activationEligibilityEpoch (data : Option (PQData))
    (v : Validator) :
    (upgradePqKeys data v).activationEligibilityEpoch = v.activationEligibilityEpoch := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_activationEpoch (data : Option (PQData)) (v : Validator) :
    (upgradePqKeys data v).activationEpoch = v.activationEpoch := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_exitEpoch (data : Option (PQData)) (v : Validator) :
    (upgradePqKeys data v).exitEpoch = v.exitEpoch := by
  rfl

@[simp, inherit_doc upgradePqKeys_withdrawalCredentials]
theorem upgradePqKeys_withdrawableEpoch (data : Option (PQData)) (v : Validator) :
    (upgradePqKeys data v).withdrawableEpoch = v.withdrawableEpoch := by
  rfl

/-- The 48-byte key field after the upgrade is the request form of the XMSS key. -/
@[simp] theorem upgradePqKeys_pubkey (data : Option (PQData)) (v : Validator) :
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
    (ok : computeValidators delay pre = .ok out) (i : Nat) (hi : i < pre.validators.data.size)
    (ho : i < out.size) :
    let v := pre.validators.data[i]
    let w := out[i]
    w.withdrawalCredentials = v.withdrawalCredentials ∧
      w.effectiveBalance = v.effectiveBalance ∧ w.slashed = v.slashed := by
  dsimp only
  obtain ⟨w, computed, eq⟩ := (computeValidators_spec ok).2 i hi ho
  rw [eq, upgradePqValidator_eq computed]
  split <;> simp

/-- At every old index, the validator after the upgrade is the one `upgradePqValidator_eq` gives.

It holds the keys that `compute_validators` assigns. -/
theorem computeValidators_eq {pre : BeaconState preset .hegota} {out : Array Validator}
    (ok : computeValidators delay pre = .ok out) (i : Nat) (hi : i < pre.validators.data.size)
    (ho : i < out.size) :
    let v := pre.validators.data[i]
    let epoch := getCurrentEpoch pre
    out[i] = upgradePqKeys (upgradePqData pre i)
      (if (pqRegisteredIndices pre).contains i then v
        else { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch :=
          if v.slashed then v.withdrawableEpoch else min v.withdrawableEpoch (epoch + delay) }) :=
  by
  obtain ⟨w, computed, eq⟩ := (computeValidators_spec ok).2 i hi ho
  rw [eq, upgradePqValidator_eq computed]

/-- Placing the keys commutes with the epoch assignment, which reads no key. -/
theorem upgradePqValidator_upgradePqKeys {epoch delay : Epoch} {registered : Bool}
    {v w : Validator} (data : Option (PQData))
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

/-- At every old index, the validator after the upgrade is the epoch assignment of the old one.

Its keys are placed. -/
theorem computeValidators_step {pre : BeaconState preset .hegota} {out : Array Validator}
    (ok : computeValidators delay pre = .ok out) (i : Nat) (hi : i < pre.validators.data.size)
    (ho : i < out.size) :
    upgradePqValidator (getCurrentEpoch pre) delay ((pqRegisteredIndices pre).contains i)
      (upgradePqKeys (upgradePqData pre i) pre.validators.data[i]) = .ok out[i] := by
  obtain ⟨w, computed, eq⟩ := (computeValidators_spec ok).2 i hi ho
  rw [eq]
  exact upgradePqValidator_upgradePqKeys _ computed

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

/-- At the former step to Izar, a validator keeps its slashed flag and effective balance.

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

/-- The registration filter keeps the slot, the block header and the latest bid.

It also keeps the builders and their payments and withdrawals. -/
theorem removeUnfinalizedPqRegistrations_frame {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedPqRegistrations pre = merged) : MergeFrame merged pre := by
  subst ok
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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

/-! ## The window of payload timeliness committees -/

/-- The window that `redrawUpgradePtcWindow` returns (spec 196f71028, fork.md).

Each position `q < P` keeps its committee, for `P = SLOTS_PER_EPOCH`.

Each later position holds the committee that `computePtc` draws on the state for its slot.

That slot is `e * P + q - P`, for the current epoch `e`. -/
theorem redrawUpgradePtcWindow_getElem {fork : Base.Fork} {gloas : .glamsterdam ≤ fork}
    {post : BeaconState preset fork} {window : PayloadTimelinessCommitteeWindow preset fork}
    (ok : redrawUpgradePtcWindow post gloas = .ok window) {position : Nat}
    (inside : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    (position < preset.SLOTS_PER_EPOCH.toNat →
      window.elements[position] = (post.ptcWindow gloas).elements[position]) ∧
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

end EthLib.Consensus
