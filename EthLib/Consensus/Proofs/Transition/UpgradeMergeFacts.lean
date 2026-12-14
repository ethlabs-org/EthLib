module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# What the consolidation merge keeps

The upgrade to PQ first merges each consolidation entry, at spec 3d396fa7a (fork.md :188–212).

It writes the validators and the balances, and replaces the registrations and two queues.

The queues are the pending consolidations and the pending partial withdrawals.

At each position it keeps the public key, the slashed flag and the activation epochs.

It also keeps the eligibility epoch and the first byte of the withdrawal credentials.

A source exits at the current epoch and is withdrawable then, with no effective balance.

A target's effective balance is its balance in whole increments, up to `MAX_EFFECTIVE_BALANCE_PQ`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset}

/-- A merge target's effective balance: a balance in whole increments, up to the PQ cap. -/
abbrev mergedEffective (preset : Preset) (b : Gwei) : Gwei :=
  min (b - b % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE_PQ

/-- With the PQ cap a whole number of increments, so is a merge target's effective balance. -/
theorem mergedEffective_aligned {b : Gwei}
    (pq : preset.MAX_EFFECTIVE_BALANCE_PQ % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    mergedEffective preset b % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  unfold mergedEffective
  rw [UInt64.min_def]
  split
  · -- The remainder is at most the balance, so the subtraction does not wrap.
    have le : b % preset.EFFECTIVE_BALANCE_INCREMENT ≤ b := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
      exact Nat.mod_le _ _
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_mod]
    simp [Nat.sub_mod_eq_zero_of_mod_eq]
  · exact pq

/-- What the merge keeps of one validator, at the current epoch `e`.

The exit and withdrawable epochs are kept, or both become `e`.

The effective balance is kept, becomes zero, or is a balance in whole increments up to the PQ cap.
-/
def MergeKeep (e : Epoch) (v w : Validator) : Prop :=
  w.pubkey = v.pubkey ∧ w.slashed = v.slashed ∧ w.activationEpoch = v.activationEpoch ∧
    w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
    w.withdrawalCredentials[0] = v.withdrawalCredentials[0] ∧
    ((w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch) ∨
      (w.exitEpoch = e ∧ w.withdrawableEpoch = e)) ∧
    (w.effectiveBalance = v.effectiveBalance ∨ w.effectiveBalance = 0 ∨
      ∃ b : Gwei, w.effectiveBalance = mergedEffective preset b)

theorem MergeKeep.refl (e : Epoch) (v : Validator) : MergeKeep (preset := preset) e v v :=
  ⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, .inl rfl⟩

theorem MergeKeep.trans {e : Epoch} {u v w : Validator} (one : MergeKeep (preset := preset) e u v)
    (two : MergeKeep (preset := preset) e v w) : MergeKeep (preset := preset) e u w := by
  obtain ⟨k1, s1, a1, l1, c1, x1, b1⟩ := one
  obtain ⟨k2, s2, a2, l2, c2, x2, b2⟩ := two
  refine ⟨k2.trans k1, s2.trans s1, a2.trans a1, l2.trans l1, c2.trans c1, ?_, ?_⟩
  · rcases x2 with ⟨xe, we⟩ | late
    · rcases x1 with ⟨xe', we'⟩ | late'
      · exact .inl ⟨xe.trans xe', we.trans we'⟩
      · exact .inr ⟨xe.trans late'.1, we.trans late'.2⟩
    · exact .inr late
  · rcases b2 with same | zero | raised
    · rcases b1 with same' | zero' | raised'
      · exact .inl (same.trans same')
      · exact .inr (.inl (same.trans zero'))
      · obtain ⟨b, eq⟩ := raised'
        exact .inr (.inr ⟨b, same.trans eq⟩)
    · exact .inr (.inl zero)
    · exact .inr (.inr raised)

/-- The merge keeps the sizes of the registry and the balances, and relates each validator. -/
def MergePositions (e : Epoch) (s t : BeaconState preset .hegota) : Prop :=
  t.validators.data.size = s.validators.data.size ∧
    t.balances.data.size = s.balances.data.size ∧
    ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧ MergeKeep (preset := preset) e v w

theorem MergePositions.refl (e : Epoch) (s : BeaconState preset .hegota) : MergePositions e s s :=
  ⟨rfl, rfl, fun _ v found => ⟨v, found, .refl e v⟩⟩

theorem MergePositions.trans {e : Epoch} {a b c : BeaconState preset .hegota}
    (one : MergePositions e a b) (two : MergePositions e b c) : MergePositions e a c := by
  refine ⟨two.1.trans one.1, two.2.1.trans one.2.1, fun i v found => ?_⟩
  obtain ⟨w, wFound, keep⟩ := one.2.2 i v found
  obtain ⟨x, xFound, keep'⟩ := two.2.2 i w wFound
  exact ⟨x, xFound, keep.trans keep'⟩

/-- A write of balances keeps the registry. -/
private theorem MergePositions.of_validators {e : Epoch} {s t : BeaconState preset .hegota}
    (validators : t.validators = s.validators)
    (balances : t.balances.data.size = s.balances.data.size) : MergePositions e s t :=
  ⟨by rw [validators], balances, fun _ v found => ⟨v, by rw [validators]; exact found, .refl e v⟩⟩

private theorem MergePositions.increaseBalance {e : Epoch} {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {d : Gwei} (computed : increaseBalance s i d = .ok t) :
    MergePositions e s t := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  exact .of_validators rfl (by simp [BeaconState.putBalance])

private theorem MergePositions.setBalance {e : Epoch} {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {b : Gwei} (set : s.setBalance i b = .ok t) : MergePositions e s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_validators rfl (by simp [BeaconState.putBalance])

/-- A write of one validator that `MergeKeep` relates to the one it replaces. -/
private theorem MergePositions.setValidator {e : Epoch} {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {v w : Validator} (found : s.validators.data[i.toNat]? = some v)
    (keep : MergeKeep (preset := preset) e v w) (set : s.setValidator i w = .ok t) :
    MergePositions e s t := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨by simp [BeaconState.putValidator], rfl, fun j u read => ?_⟩
  by_cases same : i.toNat = j
  · subst same
    obtain rfl := Option.some.inj (read.symm.trans found)
    exact ⟨w, by simp [BeaconState.putValidator], keep⟩
  · exact ⟨u, by simpa [BeaconState.putValidator, Array.getElem?_set, same] using read,
      .refl e u⟩

/-- A source exits at the epoch with no effective balance. -/
private theorem MergeKeep.source (e : Epoch) (v : Validator) :
    MergeKeep (preset := preset) e v
      { v with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e } :=
  ⟨rfl, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩, .inr (.inl rfl)⟩

/-- A target takes its balance in whole increments, up to the PQ cap. -/
private theorem MergeKeep.target (e : Epoch) (v : Validator) (b : Gwei) :
    MergeKeep (preset := preset) e v { v with effectiveBalance := mergedEffective preset b } :=
  ⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, .inr (.inr ⟨b, rfl⟩)⟩

/-- Storing the PQ cap writes only bytes 1 and 2 of the credentials. -/
private theorem MergeKeep.target_stored (e : Epoch) (v : Validator) (b : Gwei) :
    MergeKeep (preset := preset) e v (setMaxEffectiveBalance preset
      { v with effectiveBalance := mergedEffective preset b } preset.MAX_EFFECTIVE_BALANCE_PQ) :=
  ⟨rfl, rfl, rfl, rfl, by simp [setMaxEffectiveBalance], .inl ⟨rfl, rfl⟩,
    .inr (.inr ⟨b, rfl⟩)⟩

/-- A merge of one source: the target takes its balance, then the source exits with nothing. -/
private theorem MergePositions.source_step {e : Epoch} {b b1 b2 b3 : BeaconState preset .hegota}
    {target source : ValidatorIndex} {d : Gwei} {sv : Validator}
    (inc : Consensus.increaseBalance b target d = .ok b1)
    (zero : b1.setBalance source 0 = .ok b2) (found : getValidator b2 source = .ok sv)
    (set : b2.setValidator source
      { sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e } = .ok b3) :
    MergePositions e b b3 :=
  ((MergePositions.increaseBalance inc).trans (.setBalance zero)).trans
    (.setValidator (getValidator_eq_ok_iff.mp found) (.source e sv) set)

/-- A settled target takes its balance in whole increments, up to the PQ cap. -/
private theorem MergePositions.settle {e : Epoch} {b b' : BeaconState preset .hegota}
    {target : ValidatorIndex} (step : settleConsolidationTarget b target = .ok b') :
    MergePositions e b b' := by
  unfold settleConsolidationTarget at step
  repeat' first
    | (simp only [bind_ok_iff] at step)
    | (split at step)
    | (obtain ⟨_, _, step⟩ := step)
  all_goals first
    | exact .setValidator (getValidator_eq_ok_iff.mp (by assumption)) (.target_stored _ _ _) step
    | exact .setValidator (getValidator_eq_ok_iff.mp (by assumption)) (.target _ _ _) step
    | (simp [throw, throwThe, MonadExceptOf.throw] at step; done)

/-- The merge writes each position as `MergeKeep` states, at the current epoch. -/
theorem mergeConsolidationRegistrations_positions {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    MergePositions (getCurrentEpoch pre) pre merged := by
  obtain ⟨targetOf, first, second, -, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  have one : MergePositions (getCurrentEpoch pre) pre first :=
    (applyUpgradeConsolidations_invariant (MergePositions (getCurrentEpoch pre) pre)
      (fun _ _ _ _ _ _ _ _ _ _ held _ inc zero found set =>
        held.trans (.source_step inc zero found set)) (.refl _ pre) firstFold).1
  have two : MergePositions (getCurrentEpoch pre) first second :=
    foldlM_ok_invariant (fun b => MergePositions (getCurrentEpoch pre) first b)
      (fun _ _ _ held step => held.trans (.settle step)) (.refl _ first) secondFold
  exact (one.trans two).trans (.of_validators rfl rfl)

/-- Two states that differ at most in the validators and the balances. -/
private def MergeShape (s t : BeaconState preset .hegota) : Prop :=
  ∃ vs bs, t = { s with validators := vs, balances := bs }

private theorem MergeShape.refl (s : BeaconState preset .hegota) : MergeShape s s :=
  ⟨s.validators, s.balances, rfl⟩

private theorem MergeShape.trans {a b c : BeaconState preset .hegota} (one : MergeShape a b)
    (two : MergeShape b c) : MergeShape a c := by
  obtain ⟨vs, bs, rfl⟩ := one
  obtain ⟨vs', bs', rfl⟩ := two
  exact ⟨vs', bs', rfl⟩

private theorem MergeShape.putBalance (s : BeaconState preset .hegota) (i : Nat)
    (inside : i < s.balances.data.size) (b : Gwei) : MergeShape s (s.putBalance i inside b) :=
  ⟨_, _, rfl⟩

private theorem MergeShape.putValidator (s : BeaconState preset .hegota) (i : Nat)
    (inside : i < s.validators.data.size) (v : Validator) :
    MergeShape s (s.putValidator i inside v) :=
  ⟨_, _, rfl⟩

private theorem MergeShape.source_step {b b1 b2 b3 : BeaconState preset .hegota}
    {target source : ValidatorIndex} {d : Gwei} {v : Validator}
    (inc : Consensus.increaseBalance b target d = .ok b1)
    (zero : b1.setBalance source 0 = .ok b2) (set : b2.setValidator source v = .ok b3) :
    MergeShape b b3 := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact ((MergeShape.putBalance _ _ _ _).trans (.putBalance _ _ _ _)).trans (.putValidator _ _ _ _)

/-- The moves and the settling of the merge write the validators and the balances only. -/
private theorem MergeShape.folds {pre first second : BeaconState preset .hegota}
    {targetOf : List (ValidatorIndex × ValidatorIndex)}
    (firstFold : targetOf.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) pre = .ok first)
    (secondFold : (targetOf.map (·.2)).eraseDups.foldlM settleConsolidationTarget first =
      .ok second) :
    MergeShape pre second := by
  have one : MergeShape pre first :=
    (applyUpgradeConsolidations_invariant (MergeShape pre)
      (fun _ _ _ _ _ _ _ _ _ _ held _ inc zero _ set => held.trans (.source_step inc zero set))
      (.refl pre) firstFold).1
  have two : MergeShape first second := by
    refine foldlM_ok_invariant (fun b => MergeShape first b) ?_ (.refl first) secondFold
    intro b target b' held step
    unfold settleConsolidationTarget at step
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | (obtain ⟨_, rfl⟩ := setValidator_ok step
         exact held.trans (.putValidator _ _ _ _))
      | (simp [throw, throwThe, MonadExceptOf.throw] at step; done)
  exact one.trans two

/-- The merge writes the validators, the balances, the registrations and two queues only. -/
theorem mergeConsolidationRegistrations_shape {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    ∃ vs bs registrations consolidations withdrawals, merged = { pre with
      validators := vs, balances := bs, validatorPqRegistrations := registrations,
      pendingConsolidations := consolidations, pendingPartialWithdrawals := withdrawals } := by
  obtain ⟨targetOf, first, second, -, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨vs, bs, rfl⟩ := MergeShape.folds firstFold secondFold
  exact ⟨vs, bs, _, _, _, rfl⟩

/-- The upgrade to PQ carries the exit and consolidation queues of the Heze state.

So does `upgrade_to_pq` at spec 1747ff569 (fork.md).

The merge before it writes neither queue. -/
theorem upgradeToPq_departureQueues {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) := by
  obtain ⟨merged, mid, merge, upgraded, rfl⟩ := upgradeToPq_merged ok
  have carried := upgradeToPqMerged_queues upgraded
  obtain ⟨_, _, _, _, _, rfl⟩ := mergeConsolidationRegistrations_shape merge
  exact carried

/-- The merge keeps each pending partial withdrawal and pending consolidation, or moves it.

A moved entry names the target of its source, and each target is a validator of the registry. -/
theorem mergeConsolidationRegistrations_queues {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (∀ entry ∈ (merged.pendingPartialWithdrawals (by decide)).data,
      entry ∈ (pre.pendingPartialWithdrawals (by decide)).data ∨
        entry.validatorIndex.toNat < pre.validators.data.size) ∧
    ∀ entry ∈ (merged.pendingConsolidations (by decide)).data,
      entry ∈ (pre.pendingConsolidations (by decide)).data ∨
        entry.targetIndex.toNat < pre.validators.data.size := by
  obtain ⟨targetOf, first, second, targets, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  -- A moved entry names a target of `targetOf`.
  have found : ∀ index target, lookupConsolidationTarget targetOf index = some target →
      target.toNat < pre.validators.data.size := by
    intro index target lookup
    obtain ⟨p, hit, rfl⟩ := Option.map_eq_some_iff.mp lookup
    exact (getConsolidationTargets_mem targets p (List.mem_of_find?_eq_some hit)).2.1
  obtain ⟨vs, bs, rfl⟩ := MergeShape.folds firstFold secondFold
  refine ⟨fun entry member => ?_, fun entry member => ?_⟩
  · dsimp only at member
    obtain ⟨w, inPre, rfl⟩ := Array.mem_map.mp member
    split
    · exact .inr (found _ _ (by assumption))
    · exact .inl inPre
  · dsimp only at member
    obtain ⟨c, inPre, rfl⟩ := Array.mem_map.mp member
    split
    · exact .inr (found _ _ (by assumption))
    · exact .inl inPre

/-- The upgrade to PQ keeps the size of the registry. -/
theorem upgradeToPq_validators_size {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.validators.data.size = pre.validators.data.size := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  exact (computeValidators_spec (upgradeToPq_validators ok merge)).1.trans
    (mergeConsolidationRegistrations_positions merge).1

/-- The far future is the latest epoch, so the earlier of it and an epoch is that epoch. -/
private theorem min_far (e : Epoch) : min FAR_FUTURE_EPOCH e = e := by
  rw [UInt64.min_def]
  split
  · rename_i high
    apply UInt64.toNat_inj.mp
    have low := e.toNat_lt
    have := UInt64.le_iff_toNat_le.mp high
    change 18446744073709551615 ≤ _ at this
    change 18446744073709551615 = _
    omega
  · rfl

/-- The upgrade of one validator keeps its exit, or lowers it to the upgrade epoch. -/
theorem upgradePqValidator_exit {v w : Validator} {epoch delay : Epoch}
    {registered : Bool} (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w.exitEpoch = v.exitEpoch ∨ w.exitEpoch = min v.exitEpoch epoch := by
  rw [upgradePqValidator_eq ok]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- At the upgrade to PQ, a validator with no exit gets none, or exits at the upgrade epoch.

A consolidation source exits at the upgrade epoch in the merge. -/
theorem upgradeToPq_exit_of_far {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    {u w : Validator} (before : pre.validators.data[i]? = some u)
    (later : post.validators.data[i]? = some w) (far : u.exitEpoch = FAR_FUTURE_EPOCH) :
    w.exitEpoch = FAR_FUTURE_EPOCH ∨ w.exitEpoch = getCurrentEpoch pre := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok merge)
  obtain ⟨x, found, keep⟩ := (mergeConsolidationRegistrations_positions merge).2.2 i u before
  obtain ⟨inMerged, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  obtain ⟨inPost, rfl⟩ := Array.getElem?_eq_some_iff.mp later
  obtain ⟨_, role, eq⟩ := each i inMerged inPost
  rw [eq, upgradePqKeys_exitEpoch]
  rw [mergeConsolidationRegistrations_epoch merge] at role
  have exit := upgradePqValidator_exit role
  rcases keep.2.2.2.2.2.1 with ⟨kept, -⟩ | ⟨source, -⟩
  · rw [kept, far, min_far] at exit
    exact exit
  · rw [source, Std.min_self] at exit
    exact .inr (exit.elim id id)

/-- Each registration after the merge was a registration before it.

The merge drops the consolidation entries and keeps the others. -/
theorem mergeConsolidationRegistrations_registrations {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    ∀ r ∈ (merged.validatorPqRegistrations (by decide)).data,
      r ∈ (pre.validatorPqRegistrations (by decide)).data := by
  obtain ⟨targetOf, first, second, -, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨vs, bs, rfl⟩ := MergeShape.folds firstFold secondFold
  intro r member
  exact (Array.mem_filter.mp member).1

/-- The merge keeps exactly the entries that hold a key, in their order. -/
theorem mergeConsolidationRegistrations_registrations_eq {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (merged.validatorPqRegistrations (by decide)).data =
      (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData) := by
  obtain ⟨targetOf, first, second, -, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨vs, bs, rfl⟩ := MergeShape.folds firstFold secondFold
  rfl

/-- The merge keeps the public key at every position. -/
theorem mergeConsolidationRegistrations_pubkeys {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    merged.validators.data.toList.map (·.pubkey) = pre.validators.data.toList.map (·.pubkey) := by
  have positions := mergeConsolidationRegistrations_positions ok
  refine List.ext_getElem (by simp [positions.1]) fun i inMerged inPre => ?_
  simp only [List.length_map, Array.length_toList] at inMerged inPre
  obtain ⟨w, found, keep⟩ := positions.2.2 i _ (Array.getElem?_eq_getElem inPre)
  simp only [List.getElem_map, Array.getElem_toList,
    Option.some.inj ((Array.getElem?_eq_getElem inMerged).symm.trans found)]
  exact keep.1

/-- After the merge the upgrade reads the registrations it read before, less consolidation entries.

The merge keeps the keys, so the same keys derive the legacy XMSS keys. -/
theorem upgradeValidatorRegistrations_merge {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    upgradeValidatorRegistrations merged =
      (upgradeValidatorRegistrations pre).filter (!isPqConsolidation ·.pqData) := by
  have legacy : merged.validators.data.map (fun v => computeLegacyXmssPubkey v.pubkey.bytes) =
      pre.validators.data.map (fun v => computeLegacyXmssPubkey v.pubkey.bytes) := by
    apply Array.toList_inj.mp
    have same := congrArg
      (List.map fun k : Cryptography.Bls.BLSPubkey => computeLegacyXmssPubkey k.bytes)
      (mergeConsolidationRegistrations_pubkeys ok)
    simpa [List.map_map, Function.comp_def] using same
  rw [upgradeValidatorRegistrations_eq_filter, upgradeValidatorRegistrations_eq_filter, legacy,
    mergeConsolidationRegistrations_registrations_eq ok]
  apply Array.toList_inj.mp
  simp only [Array.toList_filter, List.filter_filter]
  exact List.filter_congr fun r _ => Bool.and_comm _ _

/-- The exit and withdrawable epochs at a position: kept, or set to `e` from no exit. -/
def ExitsFromFar (e : Epoch) (v w : Validator) : Prop :=
  (w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch) ∨
    (v.exitEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = e ∧ w.withdrawableEpoch = e)

/-- Each position of `pre` relates by `ExitsFromFar` to the same position of `b`. -/
private def ExitsAt (e : Epoch) (pre b : BeaconState preset .hegota) : Prop :=
  ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
    ∃ w, b.validators.data[i]? = some w ∧ ExitsFromFar e v w

/-- A write of balances keeps the exits. -/
private theorem ExitsAt.of_validators {e : Epoch} {pre b c : BeaconState preset .hegota}
    (held : ExitsAt e pre b) (same : c.validators = b.validators) : ExitsAt e pre c := by
  intro i v read
  obtain ⟨w, found, rel⟩ := held i v read
  exact ⟨w, by rw [same]; exact found, rel⟩

/-- With registered validators unexited, the merge changes an exit only from the far future.

It then sets the exit and the withdrawable epoch to the current epoch.

A consolidation source holds a registration, so it had no exit. -/
theorem mergeConsolidationRegistrations_exits {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    (registered : RegisteredValidatorsEligible.Eligible pre (by decide)) :
    ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      ∃ w, merged.validators.data[i]? = some w ∧ ExitsFromFar (getCurrentEpoch pre) v w := by
  obtain ⟨targetOf, first, second, targets, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  have refl : ExitsAt (getCurrentEpoch pre) pre pre :=
    fun _ v found => ⟨v, found, .inl ⟨rfl, rfl⟩⟩
  have one : ExitsAt (getCurrentEpoch pre) pre first := by
    refine (applyUpgradeConsolidations_invariant (ExitsAt (getCurrentEpoch pre) pre) ?_ refl
      firstFold).1
    intro b source target d b1 b2 sv b' member _ held _ inc zero _ set
    -- The source holds a registration, so it had no exit.
    obtain ⟨-, -, -, r, rIn, named⟩ := getConsolidationTargets_mem targets _ member
    obtain ⟨u, uFound, far, -⟩ :=
      registered r (Array.mem_toList_iff.mp (List.mem_filter.mp rIn).1)
    dsimp only at named
    rw [named] at uFound
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    obtain ⟨_, rfl⟩ := setBalance_ok zero
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    intro i v read
    obtain ⟨w, wFound, rel⟩ := held i v read
    by_cases same : source.toNat = i
    · subst same
      obtain rfl := Option.some.inj (read.symm.trans uFound)
      refine ⟨_, Array.getElem?_eq_getElem (by simpa [BeaconState.putValidator] using inside), ?_⟩
      simp [BeaconState.putValidator, ExitsFromFar, far]
    · exact ⟨w, by simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set,
        same] using wFound, rel⟩
  have two : ExitsAt (getCurrentEpoch pre) pre second := by
    refine foldlM_ok_invariant (fun b => ExitsAt (getCurrentEpoch pre) pre b) ?_ one secondFold
    intro b target b' held step
    unfold settleConsolidationTarget at step
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw] at step; done)
      | skip
    all_goals
      obtain ⟨inside, rfl⟩ := setValidator_ok step
      have tFound := getValidator_eq_ok_iff.mp ‹getValidator b target = .ok _›
      intro i v read
      obtain ⟨w, wFound, rel⟩ := held i v read
      by_cases same : target.toNat = i
      · subst same
        obtain rfl := Option.some.inj (wFound.symm.trans tFound)
        refine ⟨_, Array.getElem?_eq_getElem (by simpa [BeaconState.putValidator] using inside), ?_⟩
        -- The target keeps its exit and withdrawable epochs.
        rcases rel with ⟨e1, w1⟩ | ⟨far, e1, w1⟩
        · exact .inl ⟨by simp [BeaconState.putValidator, setMaxEffectiveBalance, e1],
            by simp [BeaconState.putValidator, setMaxEffectiveBalance, w1]⟩
        · exact .inr ⟨far, by simp [BeaconState.putValidator, setMaxEffectiveBalance, e1],
            by simp [BeaconState.putValidator, setMaxEffectiveBalance, w1]⟩
      · exact ⟨w, by simpa [BeaconState.putValidator, Array.getElem?_set, same] using wFound, rel⟩
  exact two.of_validators rfl

/-- The merge keeps the exit epoch of a validator that no consolidation entry names.

Only a consolidation source exits in the merge, and a target keeps its exit. -/
theorem mergeConsolidationRegistrations_exit_of_keyOnly {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) {i : Nat}
    (keyOnly : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat = i → isPqConsolidation r.pqData = false) :
    ∀ v, pre.validators.data[i]? = some v →
      ∃ w, merged.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch := by
  obtain ⟨targetOf, first, second, targets, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  let Kept (b : BeaconState preset .hegota) : Prop := ∀ v, pre.validators.data[i]? = some v →
    ∃ w, b.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch
  have one : Kept first := by
    refine (applyUpgradeConsolidations_invariant Kept ?_ (fun v found => ⟨v, found, rfl⟩)
      firstFold).1
    intro b source target d b1 b2 sv b' member _ held _ inc zero _ set
    -- The source's consolidation entry names it, so it is not `i`.
    obtain ⟨-, -, -, r, rIn, named⟩ := getConsolidationTargets_mem targets _ member
    have same : source.toNat ≠ i := by
      intro same
      have entry := List.mem_filter.mp rIn
      have key := keyOnly r (Array.mem_toList_iff.mp entry.1) (by rw [named]; exact same)
      simp [key] at entry
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    obtain ⟨_, rfl⟩ := setBalance_ok zero
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    intro v read
    obtain ⟨w, wFound, rel⟩ := held v read
    exact ⟨w, by simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set,
      same] using wFound, rel⟩
  have two : Kept second := by
    refine foldlM_ok_invariant (fun b => Kept b) ?_ one secondFold
    intro b target b' held step
    unfold settleConsolidationTarget at step
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw] at step; done)
      | skip
    all_goals
      obtain ⟨inside, rfl⟩ := setValidator_ok step
      have tFound := getValidator_eq_ok_iff.mp ‹getValidator b target = .ok _›
      intro v read
      obtain ⟨w, wFound, rel⟩ := held v read
      by_cases same : target.toNat = i
      · subst same
        obtain rfl := Option.some.inj (wFound.symm.trans tFound)
        refine ⟨_, Array.getElem?_eq_getElem (by simpa [BeaconState.putValidator] using inside), ?_⟩
        -- The target keeps its exit epoch.
        simp [BeaconState.putValidator, setMaxEffectiveBalance, rel]
      · exact ⟨w, by simpa [BeaconState.putValidator, Array.getElem?_set, same] using wFound, rel⟩
  intro v read
  exact two v read

/-- The merge moves each pending consolidation to a new target, or keeps it.

Its source stays. A new target is in the registry and holds a registration before the merge. -/
theorem mergeConsolidationRegistrations_retarget {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    ∃ g : ValidatorIndex → ValidatorIndex,
      (merged.pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data.map
          (fun c => { c with targetIndex := g c.targetIndex }) ∧
      ∀ i, g i = i ∨ ((g i).toNat < pre.validators.data.size ∧
        ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = g i) := by
  obtain ⟨targetOf, first, second, targets, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  -- Each target is in the registry and a key holder: a registration of the start.
  have registered : ∀ p ∈ targetOf, p.2.toNat < pre.validators.data.size ∧
      ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = p.2 := by
    intro p member
    obtain ⟨-, inside, keyed, -⟩ := getConsolidationTargets_mem targets p member
    obtain ⟨r, rIn, named⟩ := List.mem_map.mp keyed
    exact ⟨inside, r, Array.mem_toList_iff.mp (List.mem_filter.mp rIn).1, named⟩
  let g : ValidatorIndex → ValidatorIndex := fun i =>
    match lookupConsolidationTarget targetOf i with
    | some target => target
    | none => i
  obtain ⟨vs, bs, rfl⟩ := MergeShape.folds firstFold secondFold
  refine ⟨g, ?_, fun i => ?_⟩
  · dsimp only
    congr 1
    funext c
    simp only [g]
    split <;> rename_i found <;> simp [found]
  · simp only [g]
    split
    · rename_i target lookup
      obtain ⟨p, hit, rfl⟩ := Option.map_eq_some_iff.mp lookup
      exact .inr (registered p (List.mem_of_find?_eq_some hit))
    · exact .inl rfl

/-! ## The merge keeps an effective balance, clears it, or bounds it by the balance -/

/-- The effective balance at a registry position, or zero past its end. -/
private def ebAt {f : Fork} (s : BeaconState preset f) (i : Nat) : Nat :=
  ((s.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- The balance at a registry position, or zero past its end. -/
private def balAt {f : Fork} (s : BeaconState preset f) (i : Nat) : Nat :=
  ((s.balances.data[i]?).map (·.toNat)).getD 0

/-- A write of one validator keeps the effective balance at every other position. -/
private theorem ebAt_putValidator {s : BeaconState preset .hegota} {k : Nat}
    (inside : k < s.validators.data.size) (w : Validator) (i : Nat) :
    ebAt (s.putValidator k inside w) i =
      if k = i then w.effectiveBalance.toNat else ebAt (s) i := by
  by_cases same : k = i
  · subst same
    simp [ebAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self inside]
  · simp [ebAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_ne inside same, same]

/-- The merge keeps an effective balance, clears it, or sets it at most the merged balance.

A source exits with no effective balance.

A target takes its merged balance in whole increments, up to `MAX_EFFECTIVE_BALANCE_PQ`.

The merge moves no balance after that. -/
private theorem ebAt_mergeConsolidationRegistrations
    {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) (i : Nat) :
    ebAt (merged) i = ebAt (pre) i ∨
      ebAt (merged) i = 0 ∨
      ebAt (merged) i ≤ balAt (merged) i := by
  obtain ⟨targetOf, first, second, -, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  -- The moves keep each effective balance, or clear that of a source.
  have one : ebAt (first) i = ebAt (pre) i ∨
      ebAt (first) i = 0 := by
    refine (applyUpgradeConsolidations_invariant
      (fun b => ebAt (b) i = ebAt (pre) i ∨ ebAt (b) i = 0) ?_ (.inl rfl) firstFold).1
    intro b source target d b1 b2 sv b' _ _ held _ inc zero _ set
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    obtain ⟨_, rfl⟩ := setBalance_ok zero
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    rw [ebAt_putValidator]
    split
    · exact .inr rfl
    · simpa [ebAt, BeaconState.putBalance] using held
  -- Each target takes at most its balance, and the targets move no balance.
  have two : second.balances = first.balances ∧
      (ebAt (second) i = ebAt (first) i ∨
        ebAt (second) i ≤ balAt (second) i) := by
    refine foldlM_ok_invariant (fun b => b.balances = first.balances ∧
        (ebAt (b) i = ebAt (first) i ∨
          ebAt (b) i ≤ balAt (b) i)) ?_
      ⟨rfl, .inl rfl⟩ secondFold
    intro b target b' ⟨balances, held⟩ step
    unfold settleConsolidationTarget at step
    simp only [bind_ok_iff] at step
    obtain ⟨balance, found, validator, -, step⟩ := step
    have read := getBalance_eq_ok_iff.mp found
    -- The effective balance written is at most the balance.
    have le : (min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
        preset.MAX_EFFECTIVE_BALANCE_PQ).toNat ≤ balance.toNat := by
      have small : balance % preset.EFFECTIVE_BALANCE_INCREMENT ≤ balance := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
        exact Nat.mod_le _ _
      have below := UInt64.le_iff_toNat_le.mp (Std.min_le_left
        (a := balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
        (b := preset.MAX_EFFECTIVE_BALANCE_PQ))
      rw [UInt64.toNat_sub_of_le _ _ small] at below
      omega
    have write : ∀ w : Validator, w.effectiveBalance.toNat ≤ balance.toNat →
        b.setValidator target w = .ok b' →
        b'.balances = first.balances ∧
          (ebAt (b') i = ebAt (first) i ∨
            ebAt (b') i ≤ balAt (b') i) := by
      intro w bounded set
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      refine ⟨balances, ?_⟩
      have same : balAt (b.putValidator target.toNat inside w) i =
          balAt (b) i := rfl
      rw [ebAt_putValidator, same]
      split
      · rename_i hit
        subst hit
        exact .inr (by simpa [balAt, read] using bounded)
      · exact held
    split at step
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at step
    split at step
    · split at step
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at step
      · exact write _ le step
    · exact write _ le step
  rcases two with ⟨balances, same | bounded⟩
  · rcases one with kept | cleared
    · exact .inl (by rw [← kept, ← same]; rfl)
    · exact .inr (.inl (by rw [← cleared, ← same]; rfl))
  · exact .inr (.inr bounded)

/-- The upgrade to PQ keeps an effective balance, clears it, or sets it at most the balance.

The merge of consolidation entries clears a source and rewrites a target. -/
private theorem ebAt_upgradeToPq_cases {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) (i : Nat) :
    ebAt (post) i = ebAt (pre) i ∨ ebAt (post) i = 0 ∨
      ebAt (post) i ≤ balAt (post) i := by
  obtain ⟨merged, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok mergeOk
  have sizes := (computeValidators_spec computed).1
  -- The upgrade carries the effective balances and the balances of the merged state.
  have effective : ebAt (post) i = ebAt (merged) i := by
    by_cases inside : i < merged.validators.data.size
    · have kept := (computeValidators_kept computed i inside (sizes ▸ inside)).2.1
      simp [ebAt, Array.getElem?_eq_getElem inside,
        Array.getElem?_eq_getElem (sizes ▸ inside : i < post.validators.data.size), kept]
    · have outside : post.validators.data.size ≤ i := by omega
      simp [ebAt, Array.getElem?_eq_none outside,
        Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
  have balance : balAt (post) i = balAt (merged) i := by
    simp [balAt, upgradeToPq_balances ok mergeOk]
  rw [effective, balance]
  exact ebAt_mergeConsolidationRegistrations mergeOk i

/-- The upgrade to PQ keeps an effective balance, clears it, or sets it at most the balance.

The merge clears a source's effective balance and sets a target's from its merged balance (r820).
-/
theorem upgradeToPq_effectiveBalance_cases {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) (i : Nat) :
    ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
        ((pre.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 ∨
      ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 = 0 ∨
      ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 ≤
        ((post.balances.data[i]?).map (·.toNat)).getD 0 :=
  ebAt_upgradeToPq_cases ok i


/-- The consolidation merge of `pre` keeps the effective balance read at position `i`.

It compares only the two effective-balance reads (r829, r832).

Full validator equality across the merge implies it.

It fails for an activated source with a positive effective balance, which the merge sets to zero.
-/
def MergeKeepsAt (pre : BeaconState preset .hegota) (i : Nat) : Prop :=
  ∀ merged, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged →
    ((merged.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ((pre.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- The upgrade to PQ keeps the effective balance at a position whose merge keeps it. -/
theorem upgradeToPq_effectiveBalance_of_mergeKeepsAt {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) {i : Nat} (keeps : MergeKeepsAt pre i) :
    ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ((pre.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 := by
  obtain ⟨merged, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok mergeOk
  have sizes := (computeValidators_spec computed).1
  -- The upgrade carries the effective balances of the merged state.
  have effective : ebAt post i = ebAt merged i := by
    by_cases inside : i < merged.validators.data.size
    · have kept := (computeValidators_kept computed i inside (sizes ▸ inside)).2.1
      simp [ebAt, Array.getElem?_eq_getElem inside,
        Array.getElem?_eq_getElem (sizes ▸ inside : i < post.validators.data.size), kept]
    · have outside : post.validators.data.size ≤ i := by omega
      simp [ebAt, Array.getElem?_eq_none outside, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
  change ebAt post i = ebAt pre i
  rw [effective]
  exact keeps merged mergeOk

/-! ## The merge keeps a position, or rounds its balance to the cap -/

/-- A merge target's effective balance, as a number. -/
theorem mergedEffective_toNat (b : Gwei) :
    (mergedEffective preset b).toNat =
      min (b.toNat - b.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
  have rounded : (b - b % preset.EFFECTIVE_BALANCE_INCREMENT).toNat =
      b.toNat - b.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_mod]; exact Nat.mod_le _ _)), UInt64.toNat_mod]
  unfold mergedEffective
  rw [UInt64.min_def]
  split
  · rename_i h
    rw [rounded, Nat.min_eq_left (rounded ▸ UInt64.le_iff_toNat_le.mp h)]
  · rename_i h
    rw [Nat.min_eq_right (Nat.le_of_lt (rounded ▸ UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)))]

/-- A position the merge leaves as it was, or one of a second kind.

In the second kind the effective balance is the balance in whole increments, up to the PQ cap.

A source that ends with nothing is of the second kind. -/
private def MergedAt (pre s : BeaconState preset .hegota) (i : Nat) : Prop :=
  (s.validators.data[i]? = pre.validators.data[i]? ∧
      s.balances.data[i]? = pre.balances.data[i]?) ∨
    ∃ w b, s.validators.data[i]? = some w ∧ s.balances.data[i]? = some b ∧
      w.effectiveBalance = mergedEffective preset b

/-- Every position is merged, or is a target still to take its effective balance. -/
private def MergedOrTarget (pre s : BeaconState preset .hegota)
    (targets : List ValidatorIndex) : Prop :=
  ∀ i, MergedAt pre s i ∨ ∃ t ∈ targets, t.toNat = i

/-- One move of the merge: the source ends merged with nothing.

Its target is one of the targets still to take its effective balance. -/
private theorem MergedOrTarget.move {pre b b1 b2 b' : BeaconState preset .hegota}
    {targets : List ValidatorIndex} {source target : ValidatorIndex} {d : Gwei} {sv : Validator}
    {e : Epoch} (held : MergedOrTarget pre b targets) (isTarget : target ∈ targets)
    (inc : increaseBalance b target d = .ok b1) (zero : b1.setBalance source 0 = .ok b2)
    (set : b2.setValidator source
      { sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e } = .ok b') :
    MergedOrTarget pre b' targets := by
  obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  intro i
  by_cases isSource : source.toNat = i
  · subst isSource
    refine .inl (.inr ⟨{ sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e }, 0,
      by simp [BeaconState.putValidator, BeaconState.putBalance], by
      simp [BeaconState.putValidator, BeaconState.putBalance], ?_⟩)
    apply UInt64.toNat_inj.mp
    rw [mergedEffective_toNat]
    simp
  by_cases here : target.toNat = i
  · exact .inr ⟨target, isTarget, here⟩
  rcases held i with (⟨v, bal⟩ | ⟨w, bb, v, bal, eff⟩) | ⟨t, member, same⟩
  · refine .inl (.inl ⟨?_, ?_⟩)
    · simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource]
        using v
    · simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource,
        here] using bal
  · refine .inl (.inr ⟨w, bb, ?_, ?_, eff⟩)
    · simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource]
        using v
    · simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource,
        here] using bal
  · exact .inr ⟨t, member, same⟩

/-- One step of the merge's second pass.

A target takes its balance in whole increments, up to the PQ cap, as its effective balance. -/
private def TargetStep (b : BeaconState preset .hegota) (target : ValidatorIndex)
    (b' : BeaconState preset .hegota) : Prop :=
  ∃ (B : Gwei) (w : Validator), b.balances.data[target.toNat]? = some B ∧
    b.setValidator target w = .ok b' ∧ w.effectiveBalance = mergedEffective preset B

/-- The second pass of the merge: each target it visits ends merged. -/
private theorem MergedOrTarget.second {g : BeaconState preset .hegota → ValidatorIndex →
      Except AccessorError (BeaconState preset .hegota)}
    (spec : ∀ b t b', g b t = .ok b' → TargetStep b t b') {pre : BeaconState preset .hegota} :
    ∀ (ds : List ValidatorIndex) (b b' : BeaconState preset .hegota),
      MergedOrTarget pre b ds → ds.foldlM g b = .ok b' → MergedOrTarget pre b' []
  | [], b, b', held, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact held
  | t :: rest, b, b', held, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, first, ok⟩ := ok
    refine MergedOrTarget.second spec rest m b' (fun i => ?_) ok
    obtain ⟨B, w, read, set, eff⟩ := spec b t m first
    obtain ⟨_, rfl⟩ := setValidator_ok set
    by_cases here : t.toNat = i
    · subst here
      exact .inl (.inr ⟨w, B, by simp [BeaconState.putValidator], by
        simpa [BeaconState.putValidator] using read, eff⟩)
    rcases held i with (⟨v, bal⟩ | ⟨w', bb, v, bal, eff'⟩) | ⟨t', member, same⟩
    · exact .inl (.inl ⟨by simpa [BeaconState.putValidator, Array.getElem?_set, here] using v,
        by simpa [BeaconState.putValidator] using bal⟩)
    · exact .inl (.inr ⟨w', bb, by
        simpa [BeaconState.putValidator, Array.getElem?_set, here] using v,
        by simpa [BeaconState.putValidator] using bal, eff'⟩)
    · rcases List.mem_cons.mp member with rfl | inRest
      · exact absurd same here
      · exact .inr ⟨t', inRest, same⟩

/-- The merge leaves each position as it was, or gives it a new effective balance.

That is its balance after the merge in whole increments, up to the PQ cap.

From spec 3d396fa7a the targets are found before any move, so distinct owners are not needed. -/
theorem mergeConsolidationRegistrations_rounded {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) (i : Nat) :
    (merged.validators.data[i]? = pre.validators.data[i]? ∧
        merged.balances.data[i]? = pre.balances.data[i]?) ∨
      ∃ w b, merged.validators.data[i]? = some w ∧ merged.balances.data[i]? = some b ∧
        w.effectiveBalance = mergedEffective preset b := by
  obtain ⟨targetOf, first, second, -, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  have one : MergedOrTarget pre first (targetOf.map (·.2)) :=
    (applyUpgradeConsolidations_invariant (fun b => MergedOrTarget pre b (targetOf.map Prod.snd))
      (fun _ source target _ _ _ _ _ member _ held _ inc zero _ set =>
        held.move (List.mem_map.mpr ⟨(source, target), member, rfl⟩) inc zero set)
      (fun i => .inl (.inl ⟨rfl, rfl⟩)) firstFold).1
  have two : MergedOrTarget pre second [] := by
    refine MergedOrTarget.second (fun b t b' step => ?_) _ first second
      (fun i => (one i).imp_right fun ⟨t, member, same⟩ =>
        ⟨t, List.mem_eraseDups.mpr member, same⟩) secondFold
    unfold settleConsolidationTarget at step
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals exact ⟨_, _, getBalance_eq_ok_iff.mp (by assumption), step, rfl⟩
  rcases two i with (⟨v, bal⟩ | ⟨w, b, v, bal, eff⟩) | ⟨_, nothing, _⟩
  · exact .inl ⟨v, bal⟩
  · exact .inr ⟨w, b, v, bal, eff⟩
  · simp at nothing

/-- Where the merge changes an effective balance, the upgrade to PQ rounds the balance to it.

The effective balance after the upgrade is the balance after it in whole increments, up to the cap.

A source that is not a target ends with both at zero.
-/
theorem upgradeToPq_effectiveBalance_rounded {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) {i : Nat} (changed : ¬ MergeKeepsAt pre i) :
    ∃ w b, post.validators.data[i]? = some w ∧ post.balances.data[i]? = some b ∧
      w.effectiveBalance = mergedEffective preset b := by
  obtain ⟨merged, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok mergeOk
  have sizes := (computeValidators_spec computed).1
  rcases mergeConsolidationRegistrations_rounded mergeOk i with ⟨same, -⟩ |
    ⟨w, b, read, balance, rounded⟩
  · -- The merge leaves the validator, so it keeps the effective balance.
    refine absurd (fun other otherOk => ?_) changed
    rw [mergeOk] at otherOk
    cases otherOk
    exact congrArg (fun read => (read.map (·.effectiveBalance.toNat)).getD 0) same
  · obtain ⟨inMerged, rfl⟩ := Array.getElem?_eq_some_iff.mp read
    have inPost : i < post.validators.data.size := sizes ▸ inMerged
    have kept := (computeValidators_kept computed i inMerged inPost).2.1
    refine ⟨post.validators.data[i], b, Array.getElem?_eq_getElem inPost, ?_, kept.trans rounded⟩
    rw [upgradeToPq_balances ok mergeOk]
    exact balance

end EthLib.Consensus
