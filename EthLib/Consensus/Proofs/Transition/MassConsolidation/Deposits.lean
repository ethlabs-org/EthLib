module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Selection
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
import Mathlib.Data.List.Nodup

/-!
# The pending deposits and queues of the PQ upgrade

`compute_pending_deposits` rewrites the key of each pending deposit for a validator.

It drops a deposit for no validator that names an XMSS key, as at 9b46ad6ce (fork.md:398–422).

d6491af02 (fork.md:373–404) keeps that deposit; this branch follows pq-ring's port of 9b46ad6ce.

The upgrade copies the partial-withdrawal and consolidation queues (fork.md:567–569).

After the upgrade, applying a rewritten deposit is a checked raise of its first holder's balance.

That needs a unique lookup, and says nothing of when or whether the deposit is processed.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base Uint64 Cryptography.Bls

variable {preset : Preset}

/-- One pending deposit after the upgrade, read from the registries before and after it.

The first validator before with the deposit's key gives its key after.

A deposit for no validator is kept if it names a BLS key, and dropped if it names an XMSS key. -/
def depositAfter (before after : Array Validator) (deposit : PendingDeposit) :
    Option PendingDeposit :=
  match before.findIdx? (·.pubkey == deposit.pubkey) with
  | some i =>
    match after[i]? with
    | some w => some { deposit with pubkey := w.pubkey }
    | none => some deposit
  | none => if isLegacyPubkey deposit.pubkey.bytes then some deposit else none

/-! ## The merge and the merged upgrade -/

/-- The merge keeps the first holder of each key. -/
private theorem findIdx?_merged {pre merged : BeaconState preset .hegota}
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    (key : BLSPubkey) :
    merged.validators.data.findIdx? (·.pubkey == key) =
      pre.validators.data.findIdx? (·.pubkey == key) := by
  have keys : merged.validators.data.map (·.pubkey) = pre.validators.data.map (·.pubkey) :=
    Array.toList_inj.mp (by simpa using mergeConsolidationRegistrations_pubkeys merge)
  have found := congrArg (Array.findIdx? (· == key)) keys
  simp only [Array.findIdx?_map, Function.comp_def] at found
  exact found

/-- The merge keeps the key at each index. -/
private theorem pubkey_merged {pre merged : BeaconState preset .hegota}
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    (i : Nat) :
    (merged.validators.data[i]?).map (·.pubkey) = (pre.validators.data[i]?).map (·.pubkey) := by
  have keys := congrArg (·[i]?) (mergeConsolidationRegistrations_pubkeys merge)
  simpa using keys

/-- The merge keeps the key at each index, read inside both registries. -/
private theorem getElem_pubkey_merged {pre merged : BeaconState preset .hegota}
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    {i : Nat} (inMerged : i < merged.validators.data.size) (inPre : i < pre.validators.data.size) :
    merged.validators.data[i].pubkey = pre.validators.data[i].pubkey := by
  have kept := pubkey_merged merge i
  rw [Array.getElem?_eq_getElem inMerged, Array.getElem?_eq_getElem inPre, Option.map_some,
    Option.map_some, Option.some.injEq] at kept
  exact kept

/-- The merge writes neither the partial-withdrawal nor the consolidation queue. -/
private theorem merge_pendingQueues {s merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations s = .ok merged) :
    (merged.pendingPartialWithdrawals (by decide)).data =
        (s.pendingPartialWithdrawals (by decide)).data ∧
      (merged.pendingConsolidations (by decide)).data =
        (s.pendingConsolidations (by decide)).data := by
  let Q := fun b : BeaconState preset .hegota =>
    (b.pendingPartialWithdrawals (by decide)).data =
        (s.pendingPartialWithdrawals (by decide)).data ∧
      (b.pendingConsolidations (by decide)).data = (s.pendingConsolidations (by decide)).data
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, secondFold⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨out, secondFold⟩ := secondFold
  -- A switch of credentials writes one validator.
  have zero := upgradeCredentials_invariant (targets := []) Q
    (fun _ _ _ _ _ _ held _ set _ => by
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact held) ⟨rfl, rfl⟩ credsOk
  -- A transfer writes two balances and one validator.
  have one : Q first := (applyUpgradeConsolidations_invariant Q
    (fun _ _ _ _ _ _ _ _ _ _ _ held inc dec _ _ _ set => by
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
      unfold decreaseBalance at dec
      simp only [bind_ok_iff] at dec
      obtain ⟨_, -, zero⟩ := dec
      obtain ⟨_, rfl⟩ := setBalance_ok zero
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact held) zero.1 firstFold).1
  -- A step of the third loop writes one validator.
  refine (raiseThresholds_invariant zero.2.2 Q ?_ one secondFold).1
  intro b i v w b' _ held _ set _
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact held

/-- The merged upgrade copies the partial-withdrawal and consolidation queues. -/
private theorem upgradeToPqMerged_pendingQueues {config : Config}
    {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    (post.pendingPartialWithdrawals (by decide)).data =
        (pre.pendingPartialWithdrawals (by decide)).data ∧
      (post.pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data := by
  -- The redraw after the lookahead writes only the PTC window.
  unfold upgradeToPqMerged at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨look, ok, _, -, rfl⟩ := ok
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
  exact ⟨rfl, rfl⟩

/-! ## The pending deposits -/

/-- A successful upgrade maps each pending deposit through `depositAfter`, in queue order.

It reads the registry of the Heze state `pre` and that of `post`.

It drops each deposit that `depositAfter` gives none for. -/
theorem upgradeToPq_pendingDeposits {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.pendingDeposits (by decide)).data =
      (pre.pendingDeposits (by decide)).data.filterMap
        (depositAfter pre.validators.data post.validators.data) := by
  obtain ⟨merged, mid, merge, upgraded, rfl⟩ := upgradeToPq_merged ok
  -- The merge keeps the pending deposits.
  have pending :
      (merged.pendingDeposits (by decide)).data = (pre.pendingDeposits (by decide)).data := by
    obtain ⟨_, _, _, _, _, shape⟩ := mergeConsolidationRegistrations_shape merge
    rw [shape]
  have size := (computeValidators_spec (upgradeToPqMerged_validators upgraded)).1
  rw [upgradeToPqMerged_pendingDeposits upgraded, computePendingDeposits,
    computePendingDepositsWith_eq_scan, pending]
  refine congrArg (Array.filterMap · _) (funext fun deposit => ?_)
  unfold depositAfter
  rw [← findIdx?_merged merge, Array.findIdx?_eq_map_findFinIdx?_val]
  cases found : merged.validators.data.findFinIdx? (·.pubkey == deposit.pubkey) with
  | none => rfl
  | some index =>
    have inside : index.val < mid.validators.data.size := by rw [size]; exact index.isLt
    simp only [Option.map_some, Array.getElem?_eq_getElem inside, Fin.getElem_fin,
      upgradePqDataMap_getElem?]
    rw [upgradeToPqMerged_pendingKey upgraded index.isLt]

/-- A successful upgrade adds no pending deposit. -/
theorem upgradeToPq_pendingDeposits_size {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.pendingDeposits (by decide)).data.size ≤ (pre.pendingDeposits (by decide)).data.size := by
  rw [upgradeToPq_pendingDeposits ok]
  exact Array.size_filterMap_le

/-- A pending deposit before a successful upgrade gives one after it.

It is the deposit's image under `depositAfter`, and keeps every field of the deposit but the key.

With no validator holding the key, it is that deposit.

Otherwise the first holder `i` gives the key `XMSS_DEPOSIT_PREFIX ++ key_i`, its key after.

`kept` assumes that a validator holds the key, or that the key is a BLS key.

The upgrade drops a deposit for no validator that names an XMSS key. -/
theorem upgradeToPq_pendingDeposit {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {deposit : PendingDeposit} (queued : deposit ∈ (pre.pendingDeposits (by decide)).data)
    (kept : pre.validators.data.findIdx? (·.pubkey == deposit.pubkey) = none →
      isLegacyPubkey deposit.pubkey.bytes = true) :
    ∃ after, depositAfter pre.validators.data post.validators.data deposit = some after ∧
      after ∈ (post.pendingDeposits (by decide)).data ∧
      { after with pubkey := deposit.pubkey } = deposit ∧
      (pre.validators.data.findIdx? (·.pubkey == deposit.pubkey) = none → after = deposit) ∧
      ∀ i, pre.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some i →
        ∃ w, post.validators.data[i]? = some w ∧ after.pubkey = w.pubkey ∧
          w.pubkey = requestPubkey w.xmssPubkey := by
  have listed := upgradeToPq_pendingDeposits ok
  obtain ⟨merged, mid, merge, upgraded, rfl⟩ := upgradeToPq_merged ok
  have size := (computeValidators_spec (upgradeToPqMerged_validators upgraded)).1
  have sizePre : merged.validators.data.size = pre.validators.data.size := by
    simpa using congrArg List.length (mergeConsolidationRegistrations_pubkeys merge)
  obtain ⟨after, mapped⟩ :
      ∃ after, depositAfter pre.validators.data mid.validators.data deposit = some after := by
    unfold depositAfter
    split
    · split <;> exact ⟨_, rfl⟩
    · rename_i none
      exact ⟨deposit, by simp only [kept none, ↓reduceIte]⟩
  refine ⟨after, mapped, ?_, ?_, ?_, ?_⟩
  · rw [listed]
    exact Array.mem_filterMap.mpr ⟨deposit, queued, mapped⟩
  · unfold depositAfter at mapped
    split at mapped
    · split at mapped <;> (cases mapped; rfl)
    · split at mapped
      · cases mapped
        rfl
      · cases mapped
  · intro none
    simp only [depositAfter, none] at mapped
    split at mapped
    · exact (Option.some.inj mapped).symm
    · cases mapped
  · intro i first
    have inPre := (Array.findIdx?_eq_some_iff_getElem.mp first).1
    have inside : i < mid.validators.data.size := by rw [size, sizePre]; exact inPre
    refine ⟨_, Array.getElem?_eq_getElem inside, ?_, upgradeToPqMerged_pubkey upgraded inside⟩
    simp only [depositAfter, first, Array.getElem?_eq_getElem inside] at mapped
    rw [← Option.some.inj mapped]

/-! ## A selected source, applied or skipped -/

/-- `compute_validators` keeps each validator's BLS key until it writes the keys. -/
private theorem pubkey_of_upgradePqValidator {epoch delay : Epoch} {registered : Bool}
    {v w : Validator} (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w.pubkey = v.pubkey := by
  rw [upgradePqValidator_eq ok]
  split <;> rfl

/-- An unregistered validator's 48-byte key after the upgrade is its derived key in request form.
-/
private theorem upgradePqKeys_none_pubkey (v : Validator) :
    (upgradePqKeys none v).pubkey = requestPubkey (computeLegacyXmssPubkey v.pubkey.bytes) :=
  rfl

/-- A registered validator's 48-byte key after the upgrade is the request form of its key. -/
private theorem upgradePqKeys_some_pubkey (data : Vector UInt8 72) (v : Validator) :
    (upgradePqKeys (some data) v).pubkey = requestPubkey (pqKey data) :=
  rfl

/-- A deposit that keeps every field but the key, which is `key`, is the deposit with `key`. -/
private theorem eq_with_pubkey {after deposit : PendingDeposit} {key : BLSPubkey}
    (fields : { after with pubkey := deposit.pubkey } = deposit) (named : after.pubkey = key) :
    after = { deposit with pubkey := key } := by
  cases after
  cases deposit
  simp only [PendingDeposit.mk.injEq] at fields named ⊢
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := fields
  exact ⟨named, rfl, rfl, rfl, rfl⟩

/-- With distinct owners, two stored entries of one validator index are the same entry. -/
private theorem eq_of_owner {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) {r t : ValidatorPQRegistration}
    (rIn : r ∈ (s.validatorPqRegistrations (by decide)).data)
    (tIn : t ∈ (s.validatorPqRegistrations (by decide)).data)
    (same : r.validatorIndex = t.validatorIndex) : r = t :=
  List.inj_on_of_nodup_map owners (Array.mem_toList_iff.mpr rIn) (Array.mem_toList_iff.mpr tIn)
    same

/-- With distinct owners, a selected source has no PQ data after the merge. -/
private theorem upgradePqData_source {pre merged : BeaconState preset .hegota}
    (owners : OwnersDistinct pre (by decide))
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ getConsolidationTargets (removeUnfinalizedRegistrations pre)) :
    upgradePqData merged source.toNat = none := by
  obtain ⟨r, rIn, entry, rSource, -⟩ := getConsolidationTargets_mem rfl _ selected
  cases found : upgradePqData merged source.toNat with
  | none => rfl
  | some data =>
    exfalso
    unfold upgradePqData at found
    obtain ⟨t, hit, -⟩ := Option.map_eq_some_iff.mp found
    rw [Array.findRev?_eq_find?_reverse] at hit
    have tIn := Array.mem_reverse.mp (Array.mem_of_find?_eq_some hit)
    have named : t.validatorIndex.toNat = source.toNat := by simpa using Array.find?_some hit
    rw [upgradeValidatorRegistrations_merge merge, upgradeValidatorRegistrations_eq_filter,
      Array.mem_filter] at tIn
    obtain ⟨stored, keep⟩ := tIn
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at keep
    -- The source owns its consolidation entry, so that entry is `t`, which is no entry.
    have same := eq_of_owner (ownersDistinct_removeUnfinalizedRegistrations owners) rIn stored
      (rSource.trans (UInt64.toNat_inj.mp named).symm)
    subst same
    rw [entry] at keep
    exact Bool.noConfusion keep.1

/-- A selected source's pending deposit names the source's derived key after a successful upgrade.

The deposit after it is in the queue after the upgrade.

The source is that of a pair of `getConsolidationTargets`, applied or skipped.

`owners` (distinct owners of the registrations) rules out a self-registration of the source.

So the upgrade's PQ data of the source is none whether its pair applies or not.

At 60f972c2b a skipped source is unregistered (fork.md :141–146), so it holds its derived key.

An applied source holds it too, since moving its balance writes no key.

`first` assumes that the source is the first validator with the deposit's key. -/
theorem upgradeToPq_pendingDeposit_of_moved {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (owners : OwnersDistinct pre (by decide)) {source target : ValidatorIndex}
    (selected : (source, target) ∈ getConsolidationTargets (removeUnfinalizedRegistrations pre))
    {deposit : PendingDeposit} (queued : deposit ∈ (pre.pendingDeposits (by decide)).data)
    (first : pre.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some source.toNat) :
    depositAfter pre.validators.data post.validators.data deposit = some { deposit with
        pubkey := requestPubkey (computeLegacyXmssPubkey deposit.pubkey.bytes) } ∧
      { deposit with pubkey := requestPubkey (computeLegacyXmssPubkey deposit.pubkey.bytes) } ∈
        (post.pendingDeposits (by decide)).data := by
  obtain ⟨after, mapped, found, fields, -, matched⟩ :=
    upgradeToPq_pendingDeposit ok queued fun none => by rw [first] at none; cases none
  obtain ⟨w, read, named, -⟩ := matched _ first
  obtain ⟨merged, mid, merge, upgraded, rfl⟩ := upgradeToPq_merged ok
  obtain ⟨inPre, holds, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp first
  have sizePre : merged.validators.data.size = pre.validators.data.size := by
    simpa using congrArg List.length (mergeConsolidationRegistrations_pubkeys merge)
  have inMerged : source.toNat < merged.validators.data.size := sizePre ▸ inPre
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPqMerged_validators upgraded)
  have inMid : source.toNat < mid.validators.data.size := by rw [size]; exact inMerged
  obtain ⟨u, step, eq⟩ := each _ inMerged inMid
  -- The source keeps its BLS key through the merge, and that key is the deposit's.
  have key : merged.validators.data[source.toNat].pubkey = deposit.pubkey :=
    (getElem_pubkey_merged merge inMerged inPre).trans (beq_iff_eq.mp holds)
  have wEq : w = mid.validators.data[source.toNat] :=
    (Option.some.inj ((Array.getElem?_eq_getElem inMid).symm.trans read)).symm
  have keyAfter : w.pubkey = requestPubkey (computeLegacyXmssPubkey deposit.pubkey.bytes) := by
    rw [wEq, eq, upgradeSweepThreshold_pubkey,
      upgradePqData_source owners merge selected, upgradePqKeys_none_pubkey,
      pubkey_of_upgradePqValidator step, key]
  rw [eq_with_pubkey fields (named.trans keyAfter)] at mapped found
  exact ⟨mapped, found⟩

/-! ## The credit after the upgrade -/

/-- After a successful upgrade a pending deposit credits the first holder `i` of its key.

`first` assumes that `i` is the first validator of `pre` with the deposit's key.

`unique` assumes that no earlier validator of `post` holds `i`'s key after the upgrade.

`applyPendingDeposit` then adds the deposit's amount to `i`, and creates no validator. -/
theorem upgradeToPq_pendingDeposit_credit {config : Config} {checks : SignatureChecks}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) {i : Nat} {deposit : PendingDeposit}
    (queued : deposit ∈ (pre.pendingDeposits (by decide)).data)
    (first : pre.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some i)
    (unique : ∀ j < i, ∀ v w, post.validators.data[j]? = some v →
      post.validators.data[i]? = some w → v.pubkey ≠ w.pubkey) :
    ∃ after, depositAfter pre.validators.data post.validators.data deposit = some after ∧
      after ∈ (post.pendingDeposits (by decide)).data ∧ after.amount = deposit.amount ∧
      (∀ withdrawalCredentials : Bytes32,
        depositTargetPosition post after.pubkey withdrawalCredentials = some i) ∧
      applyPendingDeposit config checks post after = liftAccessor (do
        increaseBalance post (← liftArith (Uint64.ofNatChecked i)) deposit.amount) := by
  obtain ⟨after, mapped, found, fields, -, matched⟩ :=
    upgradeToPq_pendingDeposit ok queued fun none => by rw [first] at none; cases none
  obtain ⟨w, read, named, request⟩ := matched i first
  have amount : after.amount = deposit.amount := by rw [← fields]
  obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp read
  -- The deposit names `i`'s key in request form, which the deposit key reads back.
  --
  -- The key names an XMSS key, so the withdrawal credentials do not enter it.
  have target : ∀ withdrawalCredentials : Bytes32,
      depositTargetPosition post after.pubkey withdrawalCredentials = some i := by
    intro withdrawalCredentials
    unfold depositTargetPosition validatorDepositRecordPubkey
    rw [ite_eq_left (show Fork.pq ≤ Fork.pq from Nat.le_refl _),
      congrArg (fun key : BLSPubkey => requestPubkey
        (computeValidatorDepositPubkey key.bytes withdrawalCredentials)) (named.trans request),
      computeValidatorDepositPubkey_requestPubkey, ← request]
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨inside, by simp, fun j earlier same => ?_⟩
    exact unique j earlier _ _ (Array.getElem?_eq_getElem (Nat.lt_trans earlier inside)) read
      (by simpa using same)
  refine ⟨after, mapped, found, amount, target, ?_⟩
  simp only [applyPendingDeposit, target, amount]

/-- With distinct owners and no SHAKE256 collision, no earlier validator holds a source's key.

The source is unregistered, so it holds its derived key after the upgrade.

An earlier registered validator cannot hold a derived key, which the upgrade filters out.

An earlier unregistered validator holds its own derived key, from a different BLS key. -/
private theorem unique_of_moved {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (owners : OwnersDistinct pre (by decide))
    (noCollision : ¬ LegacyKeyCollision (pre.validators.data.toList.map (·.pubkey)))
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ getConsolidationTargets (removeUnfinalizedRegistrations pre))
    {key : BLSPubkey}
    (first : pre.validators.data.findIdx? (·.pubkey == key) = some source.toNat) :
    ∀ j < source.toNat, ∀ v w, post.validators.data[j]? = some v →
      post.validators.data[source.toNat]? = some w → v.pubkey ≠ w.pubkey := by
  intro j earlier v w readJ readS same
  obtain ⟨merged, mid, merge, upgraded, rfl⟩ := upgradeToPq_merged ok
  obtain ⟨inPre, holds, before⟩ := Array.findIdx?_eq_some_iff_getElem.mp first
  have sizePre : merged.validators.data.size = pre.validators.data.size := by
    simpa using congrArg List.length (mergeConsolidationRegistrations_pubkeys merge)
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPqMerged_validators upgraded)
  have sIn : source.toNat < merged.validators.data.size := by rw [sizePre]; exact inPre
  have jPre : j < pre.validators.data.size := by omega
  have jIn : j < merged.validators.data.size := by rw [sizePre]; exact jPre
  have sMid : source.toNat < mid.validators.data.size := by rw [size]; exact sIn
  have jMid : j < mid.validators.data.size := by rw [size]; exact jIn
  obtain ⟨us, stepS, eqS⟩ := each _ sIn sMid
  obtain ⟨uj, stepJ, eqJ⟩ := each _ jIn jMid
  have wEq : w = mid.validators.data[source.toNat] :=
    (Option.some.inj ((Array.getElem?_eq_getElem sMid).symm.trans readS)).symm
  have vEq : v = mid.validators.data[j] :=
    (Option.some.inj ((Array.getElem?_eq_getElem jMid).symm.trans readJ)).symm
  have keyS : us.pubkey = pre.validators.data[source.toNat].pubkey :=
    (pubkey_of_upgradePqValidator stepS).trans (getElem_pubkey_merged merge sIn inPre)
  have keyJ : uj.pubkey = pre.validators.data[j].pubkey :=
    (pubkey_of_upgradePqValidator stepJ).trans (getElem_pubkey_merged merge jIn jPre)
  have wKey : w.pubkey =
      requestPubkey (computeLegacyXmssPubkey pre.validators.data[source.toNat].pubkey.bytes) := by
    rw [wEq, eqS, upgradeSweepThreshold_pubkey,
      upgradePqData_source owners merge selected, upgradePqKeys_none_pubkey, keyS]
  rw [wKey, vEq, eqJ, upgradeSweepThreshold_pubkey] at same
  cases data : upgradePqData merged j with
  | none =>
    rw [data, upgradePqKeys_none_pubkey, keyJ] at same
    have derived := requestPubkey_injective same
    -- Two different BLS keys of `pre` with one derived key would be a collision.
    have equal : pre.validators.data[j].pubkey = pre.validators.data[source.toNat].pubkey := by
      refine Classical.byContradiction fun differ => noCollision ?_
      exact ⟨_, List.mem_map.mpr ⟨_, Array.getElem_mem_toList jPre, rfl⟩, _,
        List.mem_map.mpr ⟨_, Array.getElem_mem_toList inPre, rfl⟩, differ, derived⟩
    -- Then `j` holds the deposit's key before the source does.
    exact before j earlier (by rw [equal]; exact holds)
  | some d =>
    rw [data, upgradePqKeys_some_pubkey] at same
    have derived := requestPubkey_injective same
    unfold upgradePqData at data
    obtain ⟨t, hit, rfl⟩ := Option.map_eq_some_iff.mp data
    rw [Array.findRev?_eq_find?_reverse] at hit
    have tIn := Array.mem_reverse.mp (Array.mem_of_find?_eq_some hit)
    rw [upgradeValidatorRegistrations_eq_filter, Array.mem_filter] at tIn
    -- A kept registration's key is the derived key of no validator, the source's included.
    have held : pqKey t.pqData ∈
        merged.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes :=
      Array.mem_map.mpr ⟨_, Array.getElem_mem sIn,
        by rw [getElem_pubkey_merged merge sIn inPre, derived]⟩
    have fresh := tIn.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at fresh
    simp [held] at fresh

/-- After a successful upgrade a selected source's pending deposit credits it, not its target.

The source is that of a pair of `getConsolidationTargets`, applied or skipped.

Its key after the upgrade is its derived key either way (`upgradeToPq_pendingDeposit_of_moved`).

`owners` assumes distinct owners of the registrations, and `noCollision` no SHAKE256 collision.

They give the unique lookup: no earlier validator holds the source's derived key.

`first` assumes that the source is the first validator with the deposit's key. -/
theorem upgradeToPq_pendingDeposit_credit_of_moved {config : Config} {checks : SignatureChecks}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) (owners : OwnersDistinct pre (by decide))
    (noCollision : ¬ LegacyKeyCollision (pre.validators.data.toList.map (·.pubkey)))
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ getConsolidationTargets (removeUnfinalizedRegistrations pre))
    {deposit : PendingDeposit} (queued : deposit ∈ (pre.pendingDeposits (by decide)).data)
    (first : pre.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some source.toNat) :
    source ≠ target ∧
      { deposit with pubkey := requestPubkey (computeLegacyXmssPubkey deposit.pubkey.bytes) } ∈
        (post.pendingDeposits (by decide)).data ∧
      applyPendingDeposit config checks post { deposit with
        pubkey := requestPubkey (computeLegacyXmssPubkey deposit.pubkey.bytes) } =
        liftAccessor (increaseBalance post source deposit.amount) := by
  obtain ⟨r, -, entry, rSource, rTarget, -⟩ := getConsolidationTargets_mem rfl _ selected
  have apart : source ≠ target := by
    intro same
    simp only [isConsolidationEntry, bne_iff_ne, ne_eq] at entry
    exact entry (rTarget.trans (same.symm.trans rSource.symm))
  obtain ⟨mapped, found⟩ := upgradeToPq_pendingDeposit_of_moved ok owners selected queued first
  obtain ⟨after, mapped', -, -, -, credited⟩ := upgradeToPq_pendingDeposit_credit (checks := checks)
    ok queued first (unique_of_moved ok owners noCollision selected first)
  have same := Option.some.inj (mapped'.symm.trans mapped)
  subst same
  refine ⟨apart, found, ?_⟩
  rw [credited, ofNatChecked_toNat]
  simp only [liftArith, Except.mapError, bind, Except.bind]

/-! ## The other queues -/

/-- A successful upgrade copies the pending partial withdrawals and consolidations, in order. -/
theorem upgradeToPq_pendingQueues {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.pendingPartialWithdrawals (by decide)).data =
        (pre.pendingPartialWithdrawals (by decide)).data ∧
      (post.pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data := by
  obtain ⟨merged, mid, merge, upgraded, rfl⟩ := upgradeToPq_merged ok
  have carried := upgradeToPqMerged_pendingQueues upgraded
  have kept := merge_pendingQueues merge
  -- The finality filter writes only the registrations.
  exact ⟨carried.1.trans kept.1, carried.2.trans kept.2⟩

end EthLib.Consensus.MassConsolidation.Ranked
