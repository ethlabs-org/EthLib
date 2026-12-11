module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Mutators
import Std.Data.TreeSet.Lemmas

/-!
# Validators at the Heze to PQ boundary

The registry keeps its indices, credentials, effective balances and slashing flags.

Each validator takes the XMSS key and VRF root that `compute_validators` assigns.

At spec ff6b25d3e a registered validator is unchanged and an unregistered one exits; the builders,
their payments and withdrawals follow `computeBuilders` and its two companions.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- Each index of the old registry maps to the validator assigned that index's role.

It holds the keys that `compute_validators` gives it. -/
theorem computeValidators_spec {pre : BeaconState preset .hegota} {out : Array Validator}
    (ok : computeValidators delay pre = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (i : Nat) (hi : i < pre.validators.data.size) (ho : i < out.size), ∃ w,
        upgradePqValidator (getCurrentEpoch pre) delay
          ((pqRegisteredIndices pre).contains i) pre.validators.data[i] = .ok w ∧
        out[i] = upgradePqKeys (upgradePqData pre i) w := by
  unfold computeValidators at ok
  obtain ⟨len, mapped⟩ := array_mapM_ok ok
  refine ⟨by simpa using len, fun i hi ho => ?_⟩
  have atIndex := mapped i (by simpa using hi) ho
  rw [Array.getElem_zipIdx] at atIndex
  simp only [Functor.map, Except.map] at atIndex
  split at atIndex
  · cases atIndex
  · rename_i w computed
    exact ⟨w, by simpa using computed, by simpa using (Except.ok.inj atIndex).symm⟩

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

/-- Only exit and withdrawable epochs can change, as `compute_validators` at spec ff6b25d3e assigns
them: a registered validator is unchanged, and an unregistered one exits at the upgrade epoch at
the latest, withdrawable `delay` later unless it is slashed. Nothing activates. -/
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
  unfold upgradeAttestingSets at ok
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

/-- A successful upgrade of a merged Heze state: the validators of `computeValidators`, the
balances, the slot and header, the builders of `computeBuilders` with the payments and
withdrawals of spec ff6b25d3e, the latest bid carried to the PQ type, and a lookahead drawn on the
upgraded state. -/
theorem upgradeToPqMerged_steps {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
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
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .pq } ∧
      initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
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
  rename_i lookahead drawn
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk drawn
  have frame := upgradeAttestingSets_frame setsOk
  refine ⟨payments, withdrawals, ?_, paymentsOk, withdrawalsOk, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    drawn⟩ <;> rw [frame] <;> first | exact computed | rfl

/-- The upgrade of a merged Heze state carries its exit and consolidation queues. -/
theorem upgradeToPqMerged_queues {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) := by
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
  have frame := upgradeAttestingSets_frame setsOk
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [frame] <;> rfl

/-- The upgrade of a merged Heze state carries its consolidation queue. -/
theorem upgradeToPqMerged_consolidationQueue {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    post.consolidationBalanceToConsume (by decide) = pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) :=
  (upgradeToPqMerged_queues ok).2.2

/-- A successful upgrade of a merged Heze state assigns the validators that `computeValidators`
gives. -/
theorem upgradeToPqMerged_validators {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre =
      .ok post.validators.data :=
  (upgradeToPqMerged_steps ok).choose_spec.choose_spec.1

/-- A successful upgrade of a merged Heze state carries the balances. -/
theorem upgradeToPqMerged_balances {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    post.balances.data = pre.balances.data :=
  (upgradeToPqMerged_steps ok).choose_spec.choose_spec.2.2.2.1

/-- A successful upgrade of a merged Heze state keeps the slot and header, gives the builders of
`computeBuilders` with the pending payments and withdrawals of spec ff6b25d3e, and keeps the
latest bid but for its blob commitments, whose list it carries to the PQ type. -/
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

/-- The upgrade keeps the count of pending deposits. -/
theorem computePendingDeposits_size (pre : BeaconState preset .hegota)
    (validators : Array Validator) :
    (computePendingDeposits pre validators).size = (pre.pendingDeposits (by decide)).data.size :=
  Array.size_map ..

/-! ## The upgrade to PQ: the merge of consolidation entries, then the merged upgrade -/

/-- A successful upgrade to PQ merges the consolidation entries, then upgrades the merged state.

From spec 1747ff569 nothing restarts the departure queues, so the result is the merged upgrade. -/
theorem upgradeToPq_merged {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ∃ merged mid, mergeConsolidationRegistrations pre = .ok merged ∧
      upgradeToPqMerged config merged = .ok mid ∧ mid = post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨merged, computed, upgraded⟩ := ok
  exact ⟨merged, post, mapError_ok_iff.mp computed, upgraded, rfl⟩

/-- The lookahead of proposers does not read the departure queues. -/
theorem initializeProposerLookahead_queues {fork : Base.Fork} (s : BeaconState preset fork)
    (exit earliestExit consolidation earliestConsolidation) :
    initializeProposerLookahead { s with
      exitBalanceToConsume := exit, earliestExitEpoch := earliestExit,
      consolidationBalanceToConsume := consolidation,
      earliestConsolidationEpoch := earliestConsolidation } = initializeProposerLookahead s :=
  rfl

/-- Two Heze states that agree on the slot, the block header, the builders and their payments
and withdrawals, and the latest bid. -/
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

/-- The merge of consolidation entries keeps the slot, the block header, the builders and their
payments and withdrawals, and the latest bid. -/
theorem mergeConsolidationRegistrations_frame {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) : MergeFrame merged pre := by
  unfold mergeConsolidationRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨epoch, -, ok⟩ := ok
  obtain ⟨⟨first, targetOf⟩, firstFold, ok⟩ := ok
  obtain ⟨second, secondFold, ok⟩ := ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  have one : MergeFrame first pre := by
    refine foldlM_ok_invariant
      (fun (bt : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) =>
        MergeFrame bt.1 pre) ?_ (b := (pre, [])) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ firstFold
    intro ⟨b, t⟩ registration ⟨b', t'⟩ frame step
    unfold mergeConsolidationEntry at step
    dsimp only at frame step ⊢
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | exact frame
      | exact mergeFrame_trans (mergeFrame_setValidator (by assumption))
          (mergeFrame_trans (mergeFrame_setBalance (by assumption))
            (mergeFrame_trans (mergeFrame_increaseBalance (by assumption)) frame))
  have two : MergeFrame second first := by
    refine foldlM_ok_invariant (fun b => MergeFrame b first) ?_
      (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : MergeFrame first first) secondFold
    intro b target b' frame step
    unfold setTargetEffectiveBalance at step
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | exact absurd step (by simp [throw, throwThe, MonadExceptOf.throw])
      | exact mergeFrame_trans (mergeFrame_setValidator step) frame
  exact mergeFrame_trans (mergeFrame_trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ two) one

/-- The merge keeps the slot, so the current epoch. -/
theorem mergeConsolidationRegistrations_epoch {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    getCurrentEpoch merged = getCurrentEpoch pre := by
  simp only [getCurrentEpoch, (mergeConsolidationRegistrations_frame ok).1]

/-- A successful upgrade to PQ assigns the validators that `computeValidators` gives on the
merged state. -/
theorem upgradeToPq_validators {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations pre = .ok merged) :
    computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY merged =
      .ok post.validators.data := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  subst midPost
  exact upgradeToPqMerged_validators (post := mid) upgraded

/-- A successful upgrade to PQ carries the balances of the merged state. -/
theorem upgradeToPq_balances {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations pre = .ok merged) :
    post.balances.data = merged.balances.data := by
  obtain ⟨m, mid, mok, upgraded, midPost⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  subst midPost
  exact upgradeToPqMerged_balances (post := mid) upgraded

/-- A successful upgrade to PQ keeps the slot and header, gives the builders of `computeBuilders`
on the merged state with the pending payments and withdrawals of spec ff6b25d3e, and keeps the
latest bid but for its blob commitments, whose list it carries to the PQ type. -/
theorem upgradeToPq_builderFields {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations pre = .ok merged) :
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

/-- At the upgrade to PQ, each validator after it comes from the one at its index in the merged
state, as `upgradePqValidator_bounds` relates them. -/
theorem upgradeToPq_validator_bounds {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations pre = .ok merged) {i : Nat}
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
  rw [← mergeConsolidationRegistrations_epoch merge]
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

/-- A fold whose every step returns its state unchanged returns its start. -/
private theorem foldlM_ok_self {α β ε : Type} {g : β → α → Except ε β} {b : β} :
    ∀ {xs : List α}, (∀ x ∈ xs, g b x = .ok b) → xs.foldlM g b = .ok b
  | [], _ => rfl
  | x :: rest, same => by
    rw [List.foldlM_cons, same x List.mem_cons_self]
    exact foldlM_ok_self fun y member => same y (List.mem_cons_of_mem _ member)

/-- With no consolidation entry, the merge changes nothing.

`SLOTS_PER_EPOCH` is not zero, so the epoch it reads at entry exists. -/
theorem mergeConsolidationRegistrations_eq_self {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (keys : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, isPqConsolidation r.pqData = false) :
    mergeConsolidationRegistrations pre = .ok pre := by
  unfold mergeConsolidationRegistrations
  simp only [liftArith, divChecked, slots, ite_false, Except.mapError, bind, Except.bind]
  rw [foldlM_ok_self (fun r member => by
    simp [mergeConsolidationEntry, keys r (Array.mem_toList_iff.mp member), pure, Except.pure])]
  simp only [List.map_nil, List.eraseDups_nil, List.foldlM_nil, pure, Except.pure]
  -- No source has a target, so no pending entry moves.
  simp only [List.find?_nil, Option.map_none, Array.map_id_fun', id_eq]
  -- Every entry holds a key, so the filter keeps them all.
  rw [Array.filter_eq_self.mpr (fun r member => by simp [keys r member])]

/-- The upgrade writes the set of the epoch after its own, so that epoch fits in 64 bits. -/
theorem upgradeAttestingSets_next {config : Config} {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q) : (getCurrentEpoch p).toNat + 1 < 2 ^ 64 := by
  unfold upgradeAttestingSets at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, nextOk, -⟩ := bind_ok_iff.mp ok
  rw [liftArith, mapError_ok_iff] at nextOk
  simpa using (Uint64.addChecked_ok_iff.mp nextOk).1

/-- A successful upgrade to PQ is at an epoch whose successor fits in 64 bits. -/
theorem upgradeToPq_epoch_lt {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (getCurrentEpoch pre).toNat + 1 < 2 ^ 64 := by
  obtain ⟨merged, mid, merge, upgraded, -⟩ := upgradeToPq_merged ok
  have slot := (mergeConsolidationRegistrations_frame merge).1
  unfold upgradeToPqMerged at upgraded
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

It reads the validators after the upgrade. -/
theorem upgradeToPqMerged_pendingDeposits {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    (post.pendingDeposits (by decide)).data = computePendingDeposits pre post.validators.data := by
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

/-- The upgrade of a merged Heze state keeps the amount of each pending deposit.

It rewrites only the keys. -/
theorem upgradeToPqMerged_pendingAmounts {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    (post.pendingDeposits (by decide)).data.map (·.amount) =
      (pre.pendingDeposits (by decide)).data.map (·.amount) := by
  rw [upgradeToPqMerged_pendingDeposits ok]
  unfold computePendingDeposits
  apply Array.toList_inj.mp
  simp only [Array.toList_map, List.map_map]
  refine List.map_congr_left fun deposit _ => ?_
  simp only [Function.comp]
  split
  · split <;> rfl
  · rfl

/-- After the upgrade, a validator's 48-byte key is the request form of its XMSS key. -/
theorem upgradeToPqMerged_pubkey {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) {i : Nat}
    (inside : i < post.validators.data.size) :
    post.validators.data[i].pubkey = requestPubkey post.validators.data[i].xmssPubkey := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPqMerged_validators ok)
  obtain ⟨w, -, eq⟩ := each i (size ▸ inside) inside
  rw [eq]
  rfl

end EthLib.Consensus
