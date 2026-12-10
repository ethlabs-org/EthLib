module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Mutators
import Std.Data.TreeSet.Lemmas

/-!
# Validators at the Heze to PQ boundary

The registry keeps its indices, BLS keys, credentials, effective balances and slashing flags.

The attester records name at most `MAX_ACTIVE_VALIDATORS` validators, in index order.

Each is registered and active at the upgrade.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- When the same boundary upgrades Gloas through Heze to PQ, no validator has registered. -/
theorem pqSignerIndices_of_upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) (cap : UInt64) :
    pqSignerIndices cap post (pqRegisteredIndices post) = ∅ := by
  change Except.ok (upgradeHezeFields config pre) = Except.ok post at ok
  cases ok
  have empty : pqRegisteredIndices (upgradeHezeFields config pre) = ∅ := rfl
  rw [empty]
  have absent (i : Nat) : (∅ : Std.TreeSet Nat).contains i = false := rfl
  have noCandidates (xs : List (Validator × Nat)) : xs.filter (fun _ => false) = [] := by
    simp
  simp [pqSignerIndices, absent, noCandidates]

/-- Each index of the old registry maps to the validator assigned that index's role. -/
theorem computeValidators_spec {pre : BeaconState preset .hegota} {out : Array Validator}
    (ok : computeValidators delay pre = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (i : Nat) (hi : i < pre.validators.data.size) (ho : i < out.size),
        upgradePqValidator (getCurrentEpoch pre) pre.finalizedCheckpoint.epoch delay
          ((pqRegisteredIndices pre).contains i) pre.validators.data[i] = .ok out[i] := by
  unfold computeValidators at ok
  obtain ⟨len, mapped⟩ := array_mapM_ok ok
  refine ⟨by simpa using len, fun i hi ho => ?_⟩
  have atIndex := mapped i (by simpa using hi) ho
  rw [Array.getElem_zipIdx] at atIndex
  simpa using atIndex

/-- Only epochs can change, and the role of the validator fixes them.

A registered validator is active from the upgrade if its eligibility epoch is finalized.

Otherwise it keeps its epochs. -/
theorem upgradePqValidator_eq {v w : Validator} {epoch finalized delay : Epoch} {registered : Bool}
    (ok : upgradePqValidator epoch finalized delay registered v = .ok w) :
    w = if registered then
        (if v.activationEligibilityEpoch ≤ finalized then
          { v with activationEpoch := min v.activationEpoch epoch } else v)
      else if isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
          hasExecutionWithdrawalCredential v then v
      else { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch :=
        if v.slashed then v.withdrawableEpoch else min (epoch + delay) v.withdrawableEpoch } := by
  cases registered
  · simp only [upgradePqValidator, Bool.false_eq_true, ite_false, pure, Except.pure] at ok ⊢
    cases ha : (isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
        hasExecutionWithdrawalCredential v) <;>
      simp only [ha, Bool.false_eq_true, ite_false, ite_true, Except.ok.injEq] at ok ⊢
    · cases h : v.slashed <;> by_cases fit : epoch.toNat + delay.toNat < 2 ^ 64 <;>
        simp [h, liftAccessor, liftArith, addChecked, fit, Except.mapError, bind, Except.bind]
          at ok ⊢ <;> exact ok.symm
    · exact ok.symm
  · simp only [upgradePqValidator, ite_true, pure, Except.pure] at ok ⊢
    by_cases gate : v.activationEligibilityEpoch ≤ finalized <;>
      simp only [gate, ite_true, ite_false, Except.ok.injEq] at ok ⊢ <;> exact ok.symm

/-- At every old index the four fields outside the epoch assignments remain equal. -/
theorem computeValidators_kept {pre : BeaconState preset .hegota} {out : Array Validator}
    (ok : computeValidators delay pre = .ok out) (i : Nat) (hi : i < pre.validators.data.size)
    (ho : i < out.size) :
    let v := pre.validators.data[i]
    let w := out[i]
    w.pubkey = v.pubkey ∧ w.withdrawalCredentials = v.withdrawalCredentials ∧
      w.effectiveBalance = v.effectiveBalance ∧ w.slashed = v.slashed := by
  dsimp only
  rw [upgradePqValidator_eq ((computeValidators_spec ok).2 i hi ho)]
  split <;> (try split) <;> (try split) <;> simp

/-- A successful upgrade of a merged Heze state assigns the validators that `computeValidators` gives. -/
theorem upgradeToPqMerged_validators {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre =
      .ok post.validators.data := by
  unfold upgradeToPqMerged at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, computed, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ok
    exact computed
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-- A successful upgrade of a merged Heze state carries the balances. -/
theorem upgradeToPqMerged_balances {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    post.balances.data = pre.balances.data := by
  unfold upgradeToPqMerged at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ok
    rfl
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-- A successful upgrade of a merged Heze state carries the consolidation queue (spec c3bc14806). -/
theorem upgradeToPqMerged_consolidationQueue {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    post.consolidationBalanceToConsume (by decide) = pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) := by
  unfold upgradeToPqMerged at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  · simp only [bind_ok_iff] at ok
    obtain ⟨_, -, _, committees, -⟩ := ok
    simp [liftSsz, Except.mapError] at committees

/-- A successful upgrade of a merged Heze state keeps the builders, their payments and withdrawals, and the slots.

It keeps the latest bid but for its blob commitments, whose list it carries to the PQ type. -/
theorem upgradeToPqMerged_builderFields {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      post.builders (by decide) = pre.builders (by decide) ∧
      post.builderPendingPayments (by decide) = pre.builderPendingPayments (by decide) ∧
      post.builderPendingWithdrawals (by decide) = pre.builderPendingWithdrawals (by decide) ∧
      post.latestExecutionPayloadBid (by decide) =
        { pre.latestExecutionPayloadBid (by decide) with
          blobKzgCommitments :=
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .pq } := by
  unfold upgradeToPqMerged at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-- At the upgrade to PQ, a validator keeps its slashed flag and effective balance.

Its exit and withdrawable epochs can only fall, and a new exit is at most the epoch. -/
theorem upgradePqValidator_bounds {v w : Validator} {epoch finalized delay : Epoch}
    {registered : Bool}
    (ok : upgradePqValidator epoch finalized delay registered v = .ok w) :
    w.slashed = v.slashed ∧ w.effectiveBalance = v.effectiveBalance ∧
      w.withdrawableEpoch.toNat ≤ v.withdrawableEpoch.toNat ∧
      w.exitEpoch.toNat ≤ v.exitEpoch.toNat ∧
      (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch.toNat ≤ epoch.toNat) := by
  rw [upgradePqValidator_eq ok]
  have low (a b : Epoch) : (min a b).toNat ≤ a.toNat ∧ (min a b).toNat ≤ b.toNat := by
    simp only [UInt64.min_def]; split <;> simp_all [UInt64.le_iff_toNat_le]; omega
  split
  · split <;> exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, .inl rfl⟩
  split
  · exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, .inl rfl⟩
  refine ⟨rfl, rfl, ?_, (low _ _).1, .inr (low _ _).2⟩
  dsimp only
  split
  · exact Nat.le_refl _
  · exact (low _ _).2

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
  exact ⟨_, Array.getElem?_eq_getElem hi, upgradePqValidator_bounds (each i hi ho)⟩
/-- A successful upgrade of a merged Heze state draws its lookahead on the upgraded state.

The draw reads the registry, the mixes and the slot, which the upgrade has set, not the lookahead.
-/
theorem upgradeToPqMerged_proposerLookahead {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  unfold upgradeToPqMerged at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, drawn, rfl⟩ := ok
    exact drawn
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-! ## The attester records of the upgrade -/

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

/-- The attesting set of the upgrade has at most `maxActive` indices.

Each is a registered index of the registry whose validator is active at the upgrade epoch. -/
theorem pqSignerIndices_spec (maxActive : UInt64) (pre : BeaconState preset .hegota)
    (registered : Std.TreeSet Nat) :
    (pqSignerIndices maxActive pre registered).size ≤ maxActive.toNat ∧
      ∀ index ∈ pqSignerIndices maxActive pre registered, index ∈ registered ∧
        ∃ v, pre.validators.data[index]? = some v ∧
          isActiveValidator v (getCurrentEpoch pre) = true := by
  unfold pqSignerIndices
  dsimp only
  generalize hRanked : List.mergeSort _ _ = ranked
  obtain ⟨members, size⟩ := foldl_insert_spec (fun e : Validator × Nat => e.2)
    (ranked.take maxActive.toNat) ∅
  refine ⟨?_, fun index member => ?_⟩
  · have empty : (∅ : Std.TreeSet Nat).size = 0 := rfl
    have taken := List.length_take_le maxActive.toNat ranked
    omega
  rcases members index member with empty | ⟨⟨v, i⟩, inTake, rfl⟩
  · simp at empty
  have inRanked := List.mem_of_mem_take inTake
  rw [← hRanked, List.mem_mergeSort, List.mem_filter] at inRanked
  obtain ⟨inZip, passes⟩ := inRanked
  simp only [Bool.and_eq_true, Std.TreeSet.contains_iff_mem] at passes
  obtain ⟨inside, read⟩ := List.mem_zipIdx' inZip
  refine ⟨passes.1, v, ?_, passes.2⟩
  simp only [Array.length_toList] at inside
  rw [Array.getElem?_eq_getElem inside, read, Array.getElem_toList]

/-- A successful `computeAttesterRecords` checks every registration against the registry.

Its records are those of the attesting set, in index order. -/
theorem computeAttesterRecords_ok {maxActive : UInt64} {pre : BeaconState preset .hegota}
    {records : Array AttesterRecord}
    (computed : computeAttesterRecords maxActive pre = .ok records) :
    records = ((pqSignerIndices maxActive pre (pqRegisteredIndices pre)).toList.map fun index =>
      (⟨index.toUInt64, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩ : AttesterRecord)).toArray := by
  unfold computeAttesterRecords at computed
  obtain ⟨_, -, last⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at last
  exact last.symm

/-- The attester records of the upgrade to PQ.

There are at most `maxActive` of them, in strictly increasing index order.

Each starts at the genesis epoch with no exit.

Each names a registered validator of the registry, active at the upgrade epoch. -/
theorem computeAttesterRecords_spec {maxActive : UInt64} {pre : BeaconState preset .hegota}
    {records : Array AttesterRecord}
    (computed : computeAttesterRecords maxActive pre = .ok records) :
    records.size ≤ maxActive.toNat ∧
      (records.toList.map (·.validatorIndex.toNat)).Pairwise (· < ·) ∧
      ∀ record ∈ records,
        record.attesterActivationEpoch = GENESIS_EPOCH ∧
          record.attesterExitEpoch = FAR_FUTURE_EPOCH ∧
          record.validatorIndex.toNat ∈ pqRegisteredIndices pre ∧
          ∃ v, pre.validators.data[record.validatorIndex.toNat]? = some v ∧
            isActiveValidator v (getCurrentEpoch pre) = true := by
  obtain ⟨size, members⟩ := pqSignerIndices_spec maxActive pre (pqRegisteredIndices pre)
  rw [computeAttesterRecords_ok computed]
  generalize hSigners : pqSignerIndices maxActive pre (pqRegisteredIndices pre) = signers
    at size members
  -- Each index fits 64 bits, so its record names it.
  have toNat : ∀ k ∈ signers.toList, k.toUInt64.toNat = k := fun k member =>
    UInt64.toNat_ofNat_of_lt' (lt_of_mem_pqRegisteredIndices
      (members k (Std.TreeSet.mem_toList.mp member)).1)
  refine ⟨?_, ?_, fun record member => ?_⟩
  · simpa [Std.TreeSet.length_toList] using size
  · simp only [List.map_map]
    have same : signers.toList.map ((·.validatorIndex.toNat) ∘
        fun index => (⟨index.toUInt64, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩ : AttesterRecord)) =
        signers.toList := by
      conv => rhs; rw [← List.map_id signers.toList]
      exact List.map_congr_left fun k member => toNat k member
    rw [same]
    exact Std.TreeSet.ordered_toList.imp fun lt => Nat.compare_eq_lt.mp lt
  · rw [List.mem_toArray] at member
    obtain ⟨k, inList, rfl⟩ := List.mem_map.mp member
    dsimp only
    rw [toNat k inList]
    exact ⟨rfl, rfl, members k (Std.TreeSet.mem_toList.mp inList)⟩

/-- Each attester record of the upgrade names an unslashed validator.

On an arbitrary Heze state this needs two facts, which every reached state has.

A registered validator has no exit, since Heze removes the registration of one that exits.

A slashed validator has an exit. -/
theorem computeAttesterRecords_unslashed {maxActive : UInt64} {pre : BeaconState preset .hegota}
    {records : Array AttesterRecord}
    (computed : computeAttesterRecords maxActive pre = .ok records)
    (unexited : ∀ index ∈ pqRegisteredIndices pre, ∀ v, pre.validators.data[index]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH)
    (slashedExit : ∀ (index : Nat) v, pre.validators.data[index]? = some v → v.slashed = true →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ record ∈ records, ∃ v,
      pre.validators.data[record.validatorIndex.toNat]? = some v ∧ v.slashed = false := by
  intro record member
  obtain ⟨-, -, registered, v, found, -⟩ := (computeAttesterRecords_spec computed).2.2 record member
  refine ⟨v, found, ?_⟩
  cases flag : v.slashed
  · rfl
  · exact absurd (unexited _ registered v found) (slashedExit _ v found flag)

/-- A successful upgrade of a merged Heze state holds the attester records of `computeAttesterRecords`. -/
theorem upgradeToPqMerged_attesterRecords {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre =
      .ok (post.attesterRecords (by decide)).data := by
  unfold upgradeToPqMerged at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, recorded, _, -, _, -, rfl⟩ := ok
    exact recorded
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-- The upgrade to PQ never raises an activation epoch.

A registered validator takes the least of its activation and the upgrade epoch, or keeps it. -/
theorem upgradePqValidator_activation_le {v w : Validator} {epoch finalized delay : Epoch}
    {registered : Bool} (ok : upgradePqValidator epoch finalized delay registered v = .ok w) :
    w.activationEpoch.toNat ≤ v.activationEpoch.toNat := by
  rw [upgradePqValidator_eq ok]
  split
  · split
    · dsimp only
      simp only [UInt64.min_def]
      split <;> simp_all [UInt64.le_iff_toNat_le] <;> omega
    · exact Nat.le_refl _
  split
  · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- After the upgrade to PQ, each attester record names a validator of the registry.

Its activation epoch is set: the validator was active at the upgrade, which raises no activation.
-/
theorem upgradeToPqMerged_records_activated {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    ∀ record ∈ (post.attesterRecords (by decide)).data, ∃ w,
      post.validators.data[record.validatorIndex.toNat]? = some w ∧
        w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  intro record member
  obtain ⟨-, -, -, v, found, active⟩ :=
    (computeAttesterRecords_spec (upgradeToPqMerged_attesterRecords ok)).2.2 record member
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPqMerged_validators ok)
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have outside : record.validatorIndex.toNat < post.validators.data.size := size ▸ inside
  have read : pre.validators.data[record.validatorIndex.toNat] = v := by
    rw [Array.getElem?_eq_getElem inside] at found
    exact Option.some.inj found
  have step := each _ inside outside
  rw [read] at step
  refine ⟨_, Array.getElem?_eq_getElem outside, fun far => ?_⟩
  have lowered := upgradePqValidator_activation_le step
  -- Active at the upgrade: the activation is at most the epoch, which is below the exit.
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  have activated := UInt64.le_iff_toNat_le.mp active.1
  have below := UInt64.lt_iff_toNat_lt.mp active.2
  have top := v.exitEpoch.toNat_lt
  have value : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [far, value] at lowered
  omega

/-! ## The upgrade to PQ: the merge of consolidation entries, then the merged upgrade -/

/-- A successful upgrade to PQ merges the consolidation entries, upgrades the merged state, and
restarts the departure queues. -/
theorem upgradeToPq_merged {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ∃ merged mid, mergeConsolidationRegistrations pre = .ok merged ∧
      upgradeToPqMerged config merged = .ok mid ∧ restartDepartureQueues config mid = .ok post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨merged, computed, mid, upgraded, restarted⟩ := ok
  exact ⟨merged, mid, mapError_ok_iff.mp computed, upgraded, restarted⟩

/-- Restarting the departure queues writes only the four fields of the queues. -/
theorem restartDepartureQueues_frame {config : Config} {mid post : BeaconState preset .pq}
    (ok : restartDepartureQueues config mid = .ok post) :
    ∃ exit earliestExit consolidation earliestConsolidation, post = { mid with
      exitBalanceToConsume := exit, earliestExitEpoch := earliestExit,
      consolidationBalanceToConsume := consolidation,
      earliestConsolidationEpoch := earliestConsolidation } := by
  unfold restartDepartureQueues at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, rfl⟩ := ok
  exact ⟨_, _, mid.consolidationBalanceToConsume, mid.earliestConsolidationEpoch, rfl⟩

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
  obtain ⟨m, mid, mok, upgraded, restarted⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  exact upgradeToPqMerged_validators (post := mid) upgraded

/-- A successful upgrade to PQ carries the balances of the merged state. -/
theorem upgradeToPq_balances {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations pre = .ok merged) :
    post.balances.data = merged.balances.data := by
  obtain ⟨m, mid, mok, upgraded, restarted⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  exact upgradeToPqMerged_balances (post := mid) upgraded

/-- A successful upgrade to PQ keeps the builders, their payments and withdrawals, and the slots.

It keeps the latest bid but for its blob commitments, whose list it carries to the PQ type. -/
theorem upgradeToPq_builderFields {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      post.builders (by decide) = pre.builders (by decide) ∧
      post.builderPendingPayments (by decide) = pre.builderPendingPayments (by decide) ∧
      post.builderPendingWithdrawals (by decide) = pre.builderPendingWithdrawals (by decide) ∧
      post.latestExecutionPayloadBid (by decide) =
        { pre.latestExecutionPayloadBid (by decide) with
          blobKzgCommitments :=
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments.cast .pq } := by
  obtain ⟨merged, mid, merge, upgraded, restarted⟩ := upgradeToPq_merged ok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  obtain ⟨slot, header, builders, payments, withdrawals, bid⟩ :=
    mergeConsolidationRegistrations_frame merge
  rw [← slot, ← header, ← builders, ← payments, ← withdrawals, ← bid]
  exact upgradeToPqMerged_builderFields (post := mid) upgraded

/-- A successful upgrade to PQ draws its lookahead on the upgraded state. -/
theorem upgradeToPq_proposerLookahead {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  obtain ⟨_, mid, -, upgraded, restarted⟩ := upgradeToPq_merged ok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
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
  obtain ⟨m, mid, mok, upgraded, restarted⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  rw [← mergeConsolidationRegistrations_epoch merge]
  exact upgradeToPqMerged_validator_bounds (post := mid) upgraded found

/-- A successful upgrade to PQ holds the attester records of `computeAttesterRecords` on the
merged state. -/
theorem upgradeToPq_attesterRecords {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations pre = .ok merged) :
    computeAttesterRecords config.MAX_ACTIVE_VALIDATORS merged =
      .ok (post.attesterRecords (by decide)).data := by
  obtain ⟨m, mid, mok, upgraded, restarted⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  exact upgradeToPqMerged_attesterRecords (post := mid) upgraded

/-- After the upgrade to PQ, each attester record names a validator of the registry with an
activation epoch. -/
theorem upgradeToPq_records_activated {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ∀ record ∈ (post.attesterRecords (by decide)).data, ∃ w,
      post.validators.data[record.validatorIndex.toNat]? = some w ∧
        w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨_, mid, -, upgraded, restarted⟩ := upgradeToPq_merged ok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  exact upgradeToPqMerged_records_activated (post := mid) upgraded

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

/-- The upgrade to PQ restarts the exit queue and carries the consolidation queue.

So does `upgrade_to_pq` at spec c3bc14806 (fork.md).

The earliest exit epoch is the first epoch an exit can take after the upgrade epoch.

The exit balance to consume is the exit churn limit of the PQ state.

The consolidation queue is that of the merged Heze state. -/
theorem upgradeToPq_departureQueues {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ∃ first merged, computeActivationExitEpoch preset (getCurrentEpoch pre) = .ok first ∧
      post.earliestExitEpoch (by decide) = first ∧
      getExitChurnLimit config post = .ok (post.exitBalanceToConsume (by decide)) ∧
      mergeConsolidationRegistrations pre = .ok merged ∧
      post.consolidationBalanceToConsume (by decide) =
        merged.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) =
        merged.earliestConsolidationEpoch (by decide) := by
  obtain ⟨merged, mid, merge, upgraded, restarted⟩ := upgradeToPq_merged ok
  have slot : mid.slot = pre.slot :=
    (upgradeToPqMerged_builderFields upgraded).1.trans (mergeConsolidationRegistrations_frame merge).1
  have carried := upgradeToPqMerged_consolidationQueue upgraded
  unfold restartDepartureQueues at restarted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at restarted
  obtain ⟨first, computed, exit, exitOk, rfl⟩ := restarted
  refine ⟨first, merged, ?_, rfl, ?_, merge, carried.1, carried.2⟩
  · simpa [liftAccessor, liftArith, mapError_ok_iff, getCurrentEpoch, slot] using computed
  -- The churn limit reads neither queue (`churnLimits_queues`), so it is that of `post`.
  · exact mapError_ok_iff.mp exitOk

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

end EthLib.Consensus
