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

/-- The upgrade of an Izar state to PQ carries the registry, balances, queues and checkpoints.

Only the fork versions, the attesting sets, the lookahead and the window change.

The fork version moves to PQ at the current epoch, and the Izar version becomes the previous one. -/
theorem upgradeToPq_carry {config : Config} {pre : BeaconState preset .izar}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.validators.data = pre.validators.data ∧ post.balances.data = pre.balances.data ∧
      (post.previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      (post.currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data ∧
      (post.inactivityScores (by decide)).data = (pre.inactivityScores (by decide)).data ∧
      (post.pendingDeposits (by decide)).data = (pre.pendingDeposits (by decide)).data ∧
      (post.pendingPartialWithdrawals (by decide)).data =
        (pre.pendingPartialWithdrawals (by decide)).data ∧
      (post.pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data ∧
      post.slot = pre.slot ∧ post.finalizedCheckpoint = pre.finalizedCheckpoint ∧
      post.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint ∧
      post.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint ∧
      post.justificationBits = pre.justificationBits ∧ post.blockRoots = pre.blockRoots ∧
      post.genesisValidatorsRoot = pre.genesisValidatorsRoot ∧
      post.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.PQ_FORK_VERSION, getCurrentEpoch pre⟩ ∧
      post.nextWithdrawalValidatorIndex (by decide) =
        pre.nextWithdrawalValidatorIndex (by decide) ∧
      post.nextWithdrawalBuilderIndex (by decide) = pre.nextWithdrawalBuilderIndex (by decide) ∧
      post.builders (by decide) = pre.builders (by decide) ∧
      post.randaoMixes = pre.randaoMixes ∧ post.slashings = pre.slashings ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.depositBalanceToConsume (by decide) = pre.depositBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.historicalSummaries (by decide) = pre.historicalSummaries (by decide) ∧
      post.builderPendingPayments (by decide) = pre.builderPendingPayments (by decide) ∧
      post.builderPendingWithdrawals (by decide) = pre.builderPendingWithdrawals (by decide) ∧
      post.latestBlockHeader = pre.latestBlockHeader ∧
      post.latestExecutionPayloadBid (by decide) =
        recastBid .pq (pre.latestExecutionPayloadBid (by decide)) := by
  obtain ⟨mid, _, midOk, -, rfl⟩ := upgradeToPq_redraw ok
  unfold upgradeToPqLookahead at midOk
  obtain ⟨sets, setsOk, midOk⟩ := bind_ok_iff.mp midOk
  obtain ⟨lookahead, -, midOk⟩ := bind_ok_iff.mp midOk
  simp only [pure, Except.pure, Except.ok.injEq] at midOk
  subst midOk
  rw [liftAccessor, mapError_ok_iff] at setsOk
  rw [upgradeAttestingSets_frame setsOk]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The upgrade to PQ draws the lookahead of proposers on its result. -/
theorem upgradeToPq_proposerLookahead {config : Config} {pre : BeaconState preset .izar}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  obtain ⟨mid, _, midOk, -, rfl⟩ := upgradeToPq_redraw ok
  unfold upgradeToPqLookahead at midOk
  obtain ⟨sets, -, midOk⟩ := bind_ok_iff.mp midOk
  obtain ⟨lookahead, lookaheadOk, midOk⟩ := bind_ok_iff.mp midOk
  simp only [pure, Except.pure, Except.ok.injEq] at midOk
  subst midOk
  rw [liftAccessor, mapError_ok_iff] at lookaheadOk
  exact lookaheadOk

/-- The steps of the upgrade of a filtered Heze state up to the proposer lookahead.

It gives the validators of `computeValidators`, and keeps the balances, the slot and the header.

It gives the builders of `computeBuilders`, with the payments and withdrawals of spec ff6b25d3e.

It carries the latest bid to the PQ type, and draws the lookahead on the upgraded state. -/
theorem upgradeToIzarMergedLookahead_steps {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMergedLookahead config pre = .ok post) :
    ∃ payments withdrawals,
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre =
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
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .izar } ∧
      initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  unfold upgradeToIzarMergedLookahead at ok
  obtain ⟨validators, computed, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, paymentsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, withdrawalsOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i lookahead drawn
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at drawn
  refine ⟨payments, withdrawals, ?_, paymentsOk, withdrawalsOk, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    drawn⟩ <;> first | exact computed | rfl

/-- A successful upgrade of a filtered Heze state to Izar splits into its two steps.

The first is the upgrade up to the proposer lookahead.

The second writes the window that `redrawUpgradePtcWindow` draws on its result. -/
theorem upgradeToIzarMerged_redraw {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    ∃ mid window, upgradeToIzarMergedLookahead config pre = .ok mid ∧
      redrawUpgradePtcWindow mid (by decide) = .ok window ∧
      post = { mid with ptcWindow := fun _ => window } := by
  unfold upgradeToIzarMerged at ok
  obtain ⟨mid, midOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨window, windowOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  exact ⟨mid, window, midOk, mapError_ok_iff.mp windowOk, ok.symm⟩

/-- A successful upgrade of a filtered Heze state has the steps of its upgrade up to the lookahead.

They are those of `upgradeToIzarMergedLookahead_steps`. -/
theorem upgradeToIzarMerged_steps {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    ∃ payments withdrawals,
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre =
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
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .izar } ∧
      initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  -- The redraw of the window keeps every field that these read.
  replace ok := upgradeToIzarMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  have steps := upgradeToIzarMergedLookahead_steps ok
  exact steps

/-- The upgrade to Izar keeps the slot. -/
theorem upgradeToIzar_slot {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    post.slot = pre.slot := by
  unfold upgradeToIzar at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨-, -, upgraded⟩ := ok
  obtain ⟨_, _, -, -, -, -, slot, -⟩ := upgradeToIzarMerged_steps upgraded
  exact slot

/-- The upgrade of a filtered Heze state carries its exit and consolidation queues. -/
theorem upgradeToIzarMerged_queues {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) := by
  replace ok := upgradeToIzarMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  unfold upgradeToIzarMergedLookahead at ok
  obtain ⟨validators, computed, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, paymentsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, withdrawalsOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- The upgrade of a filtered Heze state carries its consolidation queue. -/
theorem upgradeToIzarMerged_consolidationQueue {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    post.consolidationBalanceToConsume (by decide) = pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) :=
  (upgradeToIzarMerged_queues ok).2.2

/-- Take a successful upgrade of a filtered Heze state.

It assigns the validators that `computeValidators` gives. -/
theorem upgradeToIzarMerged_validators {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre =
      .ok post.validators.data :=
  (upgradeToIzarMerged_steps ok).choose_spec.choose_spec.1

/-- A successful upgrade of a filtered Heze state carries the balances. -/
theorem upgradeToIzarMerged_balances {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    post.balances.data = pre.balances.data :=
  (upgradeToIzarMerged_steps ok).choose_spec.choose_spec.2.2.2.1

/-- Take a successful upgrade of a filtered Heze state.

It keeps the slot and header.

It gives the builders of `computeBuilders`.

Their pending payments and withdrawals are those of spec ff6b25d3e.

It keeps the latest bid but for its blob commitments, whose list it carries to the PQ type. -/
theorem upgradeToIzarMerged_builderFields {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      post.builders (by decide) = computeBuilders pre ∧
      computeBuilderPendingPayments pre = .ok (post.builderPendingPayments (by decide)) ∧
      computeBuilderPendingWithdrawals pre = .ok (post.builderPendingWithdrawals (by decide)) ∧
      post.latestExecutionPayloadBid (by decide) =
        { pre.latestExecutionPayloadBid (by decide) with
          blobKzgCommitments :=
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .izar } := by
  obtain ⟨_, _, -, payments, withdrawals, -, slot, header, builders, paid, withdrawn, bid, -⟩ :=
    upgradeToIzarMerged_steps ok
  exact ⟨slot, header, builders, paid ▸ payments, withdrawn ▸ withdrawals, bid⟩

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

/-- At the upgrade to Izar, each validator after it comes from the one at its index before it.

The two validators are related as `upgradePqValidator_bounds` states. -/
theorem upgradeToIzarMerged_validator_bounds {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) {i : Nat}
    {w : Validator} (found : post.validators.data[i]? = some w) :
    ∃ v, pre.validators.data[i]? = some v ∧ w.slashed = v.slashed ∧
      w.effectiveBalance = v.effectiveBalance ∧
      w.withdrawableEpoch.toNat ≤ v.withdrawableEpoch.toNat ∧
      w.exitEpoch.toNat ≤ v.exitEpoch.toNat ∧
      (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat) := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToIzarMerged_validators ok)
  obtain ⟨ho, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have hi : i < pre.validators.data.size := size ▸ ho
  obtain ⟨w, computed, eq⟩ := each i hi ho
  rw [eq]
  simpa using ⟨_, Array.getElem?_eq_getElem hi, upgradePqValidator_bounds computed⟩

/-- A successful upgrade of a filtered Heze state draws its lookahead on the upgraded state.

The draw reads the registry, the mixes, the attesting sets and the slot, not the lookahead. -/
theorem upgradeToIzarMerged_proposerLookahead {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) :=
  (upgradeToIzarMerged_steps ok).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2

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

/-! ## The upgrade to Izar: the registration filter, then the upgrade of the filtered state -/

/-- A successful upgrade to Izar filters the registrations, then upgrades the filtered state.

The filter removes the validator and builder registrations written after the finalized slot.

That is pq-orbit ab9d310cc; spec cf754297d removed only validator registrations.

From spec 1747ff569 nothing restarts the departure queues, so that upgrade is the result. -/
theorem upgradeToIzar_merged {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    ∃ merged mid,
      removeUnfinalizedPqRegistrations pre = merged ∧
      upgradeToIzarMerged config merged = .ok mid ∧ mid = post := by
  unfold upgradeToIzar at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨-, -, upgraded⟩ := ok
  exact ⟨_, post, rfl, upgraded, rfl⟩

/-- Every builder registration of a Heze state was last written by its finalized slot. -/
def BuilderRegistrationsFinalized (pre : BeaconState preset .hegota) : Prop :=
  ∀ r ∈ (pre.builderPqRegistrations (by decide)).data,
    r.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat

/-- The Heze state with only its finalized validator registrations, the filter of task 391.

pq-orbit cf754297d to 8474b4377 filtered only the validator registrations. -/
def withFinalizedValidatorRegistrations (pre : BeaconState preset .hegota) :
    BeaconState preset .hegota :=
  let finalizedSlot := pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat
  { pre with validatorPqRegistrations := fun _ =>
      ⟨(pre.validatorPqRegistrations (by decide)).data.filter (·.slot.toNat ≤ finalizedSlot)⟩ }

/-- **The bridge to task 391.** With every builder registration finalized, nothing else changes.

There `upgradeToIzar` at pq-orbit ab9d310cc equals the upgrade of task 391.

That upgrade ran the same checks.

Then it upgraded the state with its finalized validator registrations only.

So each statement of task 391 about validators carries over; builders are the behaviour change. -/
theorem upgradeToIzar_eq_finalized (config : Config) {pre : BeaconState preset .hegota}
    (finalized : BuilderRegistrationsFinalized pre) :
    upgradeToIzar config pre = (do
      let _ ← liftAccessor (liftArith do
        let _ ← Uint64.divChecked pre.slot preset.SLOTS_PER_EPOCH
        computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch)
      upgradeToIzarMerged config (withFinalizedValidatorRegistrations pre)) := by
  have same : removeUnfinalizedPqRegistrations pre = withFinalizedValidatorRegistrations pre := by
    unfold removeUnfinalizedPqRegistrations withFinalizedValidatorRegistrations
    have kept : (pre.builderPqRegistrations (by decide)).data.filter
        (fun r => decide (r.slot.toNat ≤
          pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)) =
        (pre.builderPqRegistrations (by decide)).data :=
      Array.filter_eq_self.mpr fun r member => decide_eq_true (finalized r member)
    simp only [kept]
  unfold upgradeToIzar
  rw [same]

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

/-- Take a successful upgrade to Izar.

It assigns the validators that `computeValidators` gives on the filtered state. -/
theorem upgradeToIzar_validators {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    (merge : removeUnfinalizedPqRegistrations pre = merged) :
    computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY merged =
      .ok post.validators.data := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToIzar_merged ok
  subst mok merge midPost
  exact upgradeToIzarMerged_validators (post := mid) upgraded

/-- A successful upgrade to Izar carries the balances of the filtered state. -/
theorem upgradeToIzar_balances {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    (merge : removeUnfinalizedPqRegistrations pre = merged) :
    post.balances.data = merged.balances.data := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToIzar_merged ok
  subst mok merge midPost
  exact upgradeToIzarMerged_balances (post := mid) upgraded

/-- Take a successful upgrade to Izar.

It keeps the slot and header.

It gives the builders of `computeBuilders` on the filtered state.

Their pending payments and withdrawals are those of spec ff6b25d3e.

It keeps the latest bid but for its blob commitments, whose list it carries to the PQ type. -/
theorem upgradeToIzar_builderFields {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    (merge : removeUnfinalizedPqRegistrations pre = merged) :
    post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      post.builders (by decide) = computeBuilders merged ∧
      computeBuilderPendingPayments merged = .ok (post.builderPendingPayments (by decide)) ∧
      computeBuilderPendingWithdrawals merged =
        .ok (post.builderPendingWithdrawals (by decide)) ∧
      post.latestExecutionPayloadBid (by decide) =
        { pre.latestExecutionPayloadBid (by decide) with
          blobKzgCommitments :=
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .izar } := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToIzar_merged ok
  subst mok merge midPost
  obtain ⟨slot, header, -, -, -, bid⟩ := removeUnfinalizedPqRegistrations_frame (pre := pre) rfl
  rw [← slot, ← header, ← bid]
  exact upgradeToIzarMerged_builderFields (post := mid) upgraded

/-- A successful upgrade to Izar draws its lookahead on the upgraded state. -/
theorem upgradeToIzar_proposerLookahead {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  obtain ⟨_, mid, -, upgraded, midPost⟩ := upgradeToIzar_merged ok
  subst midPost
  rw [initializeProposerLookahead_queues]
  exact upgradeToIzarMerged_proposerLookahead (post := mid) upgraded

/-- Take the upgrade to Izar, and a validator after it.

It comes from the one at its index in the filtered state.

`upgradePqValidator_bounds` relates the two. -/
theorem upgradeToIzar_validator_bounds {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    (merge : removeUnfinalizedPqRegistrations pre = merged)
    {i : Nat}
    {w : Validator} (found : post.validators.data[i]? = some w) :
    ∃ v, merged.validators.data[i]? = some v ∧ w.slashed = v.slashed ∧
      w.effectiveBalance = v.effectiveBalance ∧
      w.withdrawableEpoch.toNat ≤ v.withdrawableEpoch.toNat ∧
      w.exitEpoch.toNat ≤ v.exitEpoch.toNat ∧
      (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat) := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToIzar_merged ok
  subst mok merge midPost
  -- The filter keeps the slot, so the epoch.
  exact upgradeToIzarMerged_validator_bounds (post := mid) upgraded found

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

/-- The upgrade of a filtered state rewrites its pending deposits with `computePendingDeposits`.

It reads the keys of the validators after the upgrade from `pre`. -/
theorem upgradeToIzarMerged_pendingDeposits {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    (post.pendingDeposits (by decide)).data = computePendingDeposits pre := by
  replace ok := upgradeToIzarMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  unfold upgradeToIzarMergedLookahead at ok
  obtain ⟨validators, computed, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, paymentsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, withdrawalsOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rfl

/-- The upgrade of a filtered Heze state keeps the amount of each pending deposit that it keeps.

It keeps those that `keptAtPqUpgrade` selects, in order, and rewrites only their keys. -/
theorem upgradeToIzarMerged_pendingAmounts {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    (post.pendingDeposits (by decide)).data.toList.map (·.amount) =
      ((pre.pendingDeposits (by decide)).data.toList.filter (keptAtPqUpgrade pre)).map
        (·.amount) := by
  rw [upgradeToIzarMerged_pendingDeposits ok, computePendingDeposits]
  have kept := congrArg
    (List.map fun t : Bytes32 × Gwei × Cryptography.Bls.BLSSignature × Slot => t.2.1)
    (computePendingDepositsWith_kept (upgradePqDataMap pre) pre)
  simpa only [List.map_map, Function.comp_def] using kept

/-- After the upgrade, a validator's 48-byte key is the request form of its XMSS key. -/
theorem upgradeToIzarMerged_pubkey {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) {i : Nat}
    (inside : i < post.validators.data.size) :
    post.validators.data[i].pubkey = requestPubkey post.validators.data[i].xmssPubkey := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToIzarMerged_validators ok)
  obtain ⟨w, -, eq⟩ := each i (size ▸ inside) inside
  rw [eq]
  rfl

/-- The key that `computePendingDeposits` reads from `pre` at an index is the upgraded key there.

It is the 48-byte key of the validator at that index after the upgrade, which the spec reads. -/
theorem upgradeToIzarMerged_pendingKey {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) {i : Nat}
    (inPre : i < pre.validators.data.size) :
    (upgradePqKeys (upgradePqData pre i) pre.validators.data[i]).pubkey =
      -- The upgrade keeps the size of the registry, so `i` is in range after it too.
      (post.validators.data[i]'((computeValidators_spec (upgradeToIzarMerged_validators ok)).1 ▸
        inPre)).pubkey := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToIzarMerged_validators ok)
  obtain ⟨w, computed, eq⟩ := each i inPre (size ▸ inPre)
  rw [eq, upgradePqValidator_eq computed]
  -- The epochs change, and the keys read only the BLS key.
  split <;> rfl


/-! ## The window of payload timeliness committees -/

/-- The upgrade up to the proposer lookahead cuts each committee of the Heze window.

Each keeps its first `PTC_SIZE_PQ` members. -/
theorem upgradeToIzarMergedLookahead_ptcWindow {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMergedLookahead config pre = .ok post)
    {position : Nat}
    (inside : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    (post.ptcWindow (by decide)).elements[position].toList =
      (pre.ptcWindow (by decide)).elements[position].toList.take preset.PTC_SIZE_PQ.toNat := by
  unfold upgradeToIzarMergedLookahead at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  -- The lookahead writes no committee of the window.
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

/-- The window after a successful upgrade of a filtered Heze state (spec 196f71028, fork.md).

Let `P = SLOTS_PER_EPOCH`, and `e` be the upgrade epoch.

Each position `q < P`, of the epoch before, holds the first `PTC_SIZE_PQ` members of its committee.

Each later position holds the committee that `computePtc` draws on the upgraded state for its slot.

That slot is `e * P + q - P`. -/
theorem upgradeToIzarMerged_ptcWindow {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post)
    {position : Nat}
    (inside : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    (position < preset.SLOTS_PER_EPOCH.toNat →
      (post.ptcWindow (by decide)).elements[position].toList =
        (pre.ptcWindow (by decide)).elements[position].toList.take preset.PTC_SIZE_PQ.toNat) ∧
    (preset.SLOTS_PER_EPOCH.toNat ≤ position → ∃ slot,
      ptcWindowSlot preset (getCurrentEpoch pre) (position - preset.SLOTS_PER_EPOCH.toNat) =
        .ok slot ∧ computePtc post slot = .ok (post.ptcWindow (by decide)).elements[position]) := by
  obtain ⟨mid, window, midOk, windowOk, rfl⟩ := upgradeToIzarMerged_redraw ok
  obtain ⟨kept, drawn⟩ := redrawUpgradePtcWindow_getElem windowOk inside
  have slot := (upgradeToIzarMergedLookahead_steps midOk).choose_spec.choose_spec.2.2.2.2.1
  have epoch : getCurrentEpoch mid = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot]
  refine ⟨fun before => ?_, fun after => ?_⟩
  · show window.elements[position].toList = _
    rw [kept before]
    exact upgradeToIzarMergedLookahead_ptcWindow midOk inside
  · obtain ⟨s, sOk, computed⟩ := drawn after
    -- The draw reads no committee of the window, so it is the same on the upgraded state.
    exact ⟨s, epoch ▸ sOk, computed⟩

end EthLib.Consensus
