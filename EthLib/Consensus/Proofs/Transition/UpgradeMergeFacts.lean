module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# What the consolidation merge keeps

The upgrade to PQ first runs `process_validator_pq_registrations` (50179bbb9, fork.md :206–233).

It writes the validators and the balances only, and keeps the registrations and both queues.

At each position it keeps the public key, the slashed flag and the activation epochs.

It also keeps the eligibility epoch, and the first byte of the credentials.

The one exception is `0x01`, which becomes `0x02`.

A source exits at the current epoch and is withdrawable then, with no effective balance.

A target's effective balance is its balance in whole increments, capped.

Every other registered validator's effective balance is capped.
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

/-- A cap that the merge applies to an effective balance (spec 50179bbb9, fork.md :232).

It is a whole number of increments when the preset's largest values are. -/
def MergeCap (preset : Preset) (m : Gwei) : Prop :=
  MaxEffectiveBalancesAligned preset → m % preset.EFFECTIVE_BALANCE_INCREMENT = 0

/-- The smaller of two caps is a cap. -/
theorem MergeCap.min {m n : Gwei} (one : MergeCap preset m) (two : MergeCap preset n) :
    MergeCap preset (Min.min m n) := fun aligned => by
  rw [UInt64.min_def]
  split
  · exact one aligned
  · exact two aligned

/-- `min` on 64-bit words is associative. -/
private theorem uint64_min_assoc (a b c : UInt64) : min (min a b) c = min a (min b c) := by
  apply UInt64.toNat_inj.mp
  have toNat_min : ∀ x y : UInt64, (min x y).toNat = Nat.min x.toNat y.toNat := by
    intro x y
    rw [UInt64.min_def]
    split
    · rename_i h; exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)).symm
    · rename_i h
      have := mt UInt64.le_iff_toNat_le.mpr h
      exact (Nat.min_eq_right (by omega)).symm
  simp only [toNat_min]
  exact Nat.min_assoc _ _ _

/-- What the merge keeps of one validator, at the current epoch `e` (spec 50179bbb9).

The first byte of the credentials is kept, or `0x01` becomes `0x02`.

The exit and withdrawable epochs are kept, or both become `e`.

The effective balance is kept, capped, or a balance in whole increments, capped.

A source's zero is the last form with a zero balance. -/
def MergeKeep (e : Epoch) (v w : Validator) : Prop :=
  w.pubkey = v.pubkey ∧ w.slashed = v.slashed ∧ w.activationEpoch = v.activationEpoch ∧
    w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
    (w.withdrawalCredentials[0] = v.withdrawalCredentials[0] ∨
      (v.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
        w.withdrawalCredentials[0] = COMPOUNDING_WITHDRAWAL_PREFIX[0])) ∧
    ((w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch) ∨
      (w.exitEpoch = e ∧ w.withdrawableEpoch = e)) ∧
    (w.effectiveBalance = v.effectiveBalance ∨
      (∃ m, MergeCap preset m ∧ w.effectiveBalance = min v.effectiveBalance m) ∨
      ∃ b m, MergeCap preset m ∧
        w.effectiveBalance = min (b - b % preset.EFFECTIVE_BALANCE_INCREMENT) m)

theorem MergeKeep.refl (e : Epoch) (v : Validator) : MergeKeep (preset := preset) e v v :=
  ⟨rfl, rfl, rfl, rfl, .inl rfl, .inl ⟨rfl, rfl⟩, .inl rfl⟩

theorem MergeKeep.trans {e : Epoch} {u v w : Validator} (one : MergeKeep (preset := preset) e u v)
    (two : MergeKeep (preset := preset) e v w) : MergeKeep (preset := preset) e u w := by
  obtain ⟨k1, s1, a1, l1, c1, x1, b1⟩ := one
  obtain ⟨k2, s2, a2, l2, c2, x2, b2⟩ := two
  refine ⟨k2.trans k1, s2.trans s1, a2.trans a1, l2.trans l1, ?_, ?_, ?_⟩
  · rcases c2 with same | ⟨eth1, comp⟩
    · rcases c1 with same' | ⟨eth1', comp'⟩
      · exact .inl (same.trans same')
      · exact .inr ⟨eth1', same.trans comp'⟩
    · rcases c1 with same' | ⟨-, comp'⟩
      · exact .inr ⟨same'.symm.trans eth1, comp⟩
      · exact absurd (comp'.symm.trans eth1) (by decide)
  · rcases x2 with ⟨xe, we⟩ | late
    · rcases x1 with ⟨xe', we'⟩ | late'
      · exact .inl ⟨xe.trans xe', we.trans we'⟩
      · exact .inr ⟨xe.trans late'.1, we.trans late'.2⟩
    · exact .inr late
  · rcases b2 with same | ⟨m2, cap2, capped⟩ | target
    · rw [same]; exact b1
    · rw [capped]
      rcases b1 with same' | ⟨m1, cap1, capped'⟩ | ⟨b, m1, cap1, target'⟩
      · exact .inr (.inl ⟨m2, cap2, by rw [same']⟩)
      · exact .inr (.inl ⟨_, cap1.min cap2, by rw [capped', uint64_min_assoc]⟩)
      · exact .inr (.inr ⟨b, _, cap1.min cap2, by rw [target', uint64_min_assoc]⟩)
    · exact .inr (.inr target)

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

/-- A source's effective balance falls to its remainder in whole increments, or stays.

A drained source exits at the epoch; one with a remainder keeps its epochs. -/
theorem MergeKeep.source (e : Epoch) (bal : Gwei) (v : Validator) :
    MergeKeep (preset := preset) e v (sourceRecord preset e bal v) := by
  have cap : MergeCap preset (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) :=
    fun _ => aligned_rounded bal
  unfold sourceRecord
  split
  · exact ⟨rfl, rfl, rfl, rfl, .inl rfl, .inr ⟨rfl, rfl⟩, .inr (.inl ⟨_, cap, rfl⟩)⟩
  · exact ⟨rfl, rfl, rfl, rfl, .inl rfl, .inl ⟨rfl, rfl⟩, .inr (.inl ⟨_, cap, rfl⟩)⟩

private theorem MergePositions.decreaseBalance {e : Epoch} {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {d : Gwei} (computed : Consensus.decreaseBalance s i d = .ok t) :
    MergePositions e s t := by
  unfold Consensus.decreaseBalance at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, -, set⟩ := computed
  exact .setBalance set

/-- A transfer from one source: the target gains the amount, and the source loses it.

Then `sourceRecord` writes the source. -/
private theorem MergePositions.source_step {e : Epoch} {b b1 b2 b3 : BeaconState preset .hegota}
    {target source : ValidatorIndex} {d bal : Gwei} {sv : Validator}
    (inc : Consensus.increaseBalance b target d = .ok b1)
    (dec : Consensus.decreaseBalance b1 source d = .ok b2) (found : getValidator b2 source = .ok sv)
    (set : b2.setValidator source (sourceRecord preset e bal sv) = .ok b3) :
    MergePositions e b b3 :=
  ((MergePositions.increaseBalance inc).trans (.decreaseBalance dec)).trans
    (.setValidator (getValidator_eq_ok_iff.mp found) (.source e bal sv) set)

/-- A write of the threshold passes sets the credentials and caps the effective balance. -/
private theorem MergePositions.write {e : Epoch} {targets : List ValidatorIndex}
    {registered : Array ValidatorPQRegistration}
    {b b' : BeaconState preset .hegota} {i : ValidatorIndex} {v w : Validator}
    (vOk : getValidator b i = .ok v) (set : b.setValidator i w = .ok b')
    (written : ThresholdWrite targets registered b i v w) : MergePositions e b b' := by
  obtain ⟨⟨wEq, byte, -⟩, eb, -⟩ := written
  refine .setValidator (getValidator_eq_ok_iff.mp vOk) ?_ set
  refine ⟨by rw [wEq], by rw [wEq], by rw [wEq], by rw [wEq], byte,
    .inl ⟨by rw [wEq], by rw [wEq]⟩, ?_⟩
  rcases eb with same | ⟨m, -, cap, (⟨-, capped⟩ | ⟨-, bal, -, target⟩)⟩
  · exact .inl same
  · exact .inr (.inl ⟨m, cap, capped⟩)
  · exact .inr (.inr ⟨bal, m, cap, target⟩)

/-- The merge writes each position as `MergeKeep` states, at the current epoch. -/
theorem mergeConsolidationRegistrations_positions {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    MergePositions (getCurrentEpoch pre) pre merged := by
  exact (mergeConsolidationRegistrations_invariant (MergePositions (getCurrentEpoch pre) pre)
    (fun _ _ _ _ _ _ held vOk set written => held.trans (.write vOk set written))
    (fun _ _ _ _ _ _ _ _ _ _ _ held inc dec found _ _ set =>
      held.trans (.source_step inc dec found set)) (.refl _ pre) ok).1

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
    (dec : Consensus.decreaseBalance b1 source d = .ok b2)
    (set : b2.setValidator source v = .ok b3) : MergeShape b b3 := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  unfold Consensus.decreaseBalance at dec
  simp only [bind_ok_iff] at dec
  obtain ⟨_, -, zero⟩ := dec
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact ((MergeShape.putBalance _ _ _ _).trans (.putBalance _ _ _ _)).trans (.putValidator _ _ _ _)

/-- The merge writes the validators and the balances only. -/
private theorem MergeShape.merge {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) : MergeShape pre merged := by
  refine (mergeConsolidationRegistrations_invariant (MergeShape pre) ?_
    (fun _ _ _ _ _ _ _ _ _ _ _ held inc dec _ _ _ set => held.trans (.source_step inc dec set))
    (.refl pre) ok).1
  intro b i v w b' _ held _ set _
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact held.trans (.putValidator _ _ _ _)

/-- The merge writes the validators, the balances, the registrations and two queues only.

From spec 50179bbb9 it keeps the registrations and both queues. -/
theorem mergeConsolidationRegistrations_shape {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    ∃ vs bs registrations consolidations withdrawals, merged = { pre with
      validators := vs, balances := bs, validatorPqRegistrations := registrations,
      pendingConsolidations := consolidations, pendingPartialWithdrawals := withdrawals } := by
  obtain ⟨vs, bs, rfl⟩ := MergeShape.merge ok
  exact ⟨vs, bs, pre.validatorPqRegistrations, pre.pendingConsolidations,
    pre.pendingPartialWithdrawals, rfl⟩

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

A moved entry names a validator of the registry. From spec 50179bbb9 none moves. -/
theorem mergeConsolidationRegistrations_queues {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (∀ entry ∈ (merged.pendingPartialWithdrawals (by decide)).data,
      entry ∈ (pre.pendingPartialWithdrawals (by decide)).data ∨
        entry.validatorIndex.toNat < pre.validators.data.size) ∧
    ∀ entry ∈ (merged.pendingConsolidations (by decide)).data,
      entry ∈ (pre.pendingConsolidations (by decide)).data ∨
        entry.targetIndex.toNat < pre.validators.data.size := by
  obtain ⟨vs, bs, rfl⟩ := MergeShape.merge ok
  exact ⟨fun _ member => .inl member, fun _ member => .inl member⟩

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

A drained consolidation source exits at the upgrade epoch in the merge (b2ac52cef).

One that keeps a remainder keeps its exit there. -/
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
  rw [eq, upgradeSweepThreshold_exitEpoch, upgradePqKeys_exitEpoch]
  rw [mergeConsolidationRegistrations_epoch merge] at role
  have exit := upgradePqValidator_exit role
  rcases keep.2.2.2.2.2.1 with ⟨kept, -⟩ | ⟨source, -⟩
  · rw [kept, far, min_far] at exit
    exact exit
  · rw [source, Std.min_self] at exit
    exact .inr (exit.elim id id)

/-- Each registration after the merge was a registration before it. -/
theorem mergeConsolidationRegistrations_registrations {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    ∀ r ∈ (merged.validatorPqRegistrations (by decide)).data,
      r ∈ (pre.validatorPqRegistrations (by decide)).data := by
  obtain ⟨vs, bs, rfl⟩ := MergeShape.merge ok
  exact fun _ member => member

/-- The merge keeps every registration, in its order (spec 50179bbb9). -/
theorem mergeConsolidationRegistrations_registrations_eq {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (merged.validatorPqRegistrations (by decide)).data =
      (pre.validatorPqRegistrations (by decide)).data := by
  obtain ⟨vs, bs, rfl⟩ := MergeShape.merge ok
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

/-- After the merge the upgrade reads the registrations it read before.

The merge keeps the registrations and the keys, so the same keys derive the legacy XMSS keys. -/
theorem upgradeValidatorRegistrations_merge {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    upgradeValidatorRegistrations merged = upgradeValidatorRegistrations pre := by
  have legacy : merged.validators.data.map (fun v => computeLegacyXmssPubkey v.pubkey.bytes) =
      pre.validators.data.map (fun v => computeLegacyXmssPubkey v.pubkey.bytes) := by
    apply Array.toList_inj.mp
    have same := congrArg
      (List.map fun k : Cryptography.Bls.BLSPubkey => computeLegacyXmssPubkey k.bytes)
      (mergeConsolidationRegistrations_pubkeys ok)
    simpa [List.map_map, Function.comp_def] using same
  rw [upgradeValidatorRegistrations_eq_filter, upgradeValidatorRegistrations_eq_filter, legacy,
    mergeConsolidationRegistrations_registrations_eq ok]

/-- The moves of the merge keep the registrations of validators for themselves.

They keep the registrations and the keys, as the whole merge does. -/
theorem upgradeValidatorRegistrations_moves {pre first : BeaconState preset .hegota}
    {transfers : List (ValidatorIndex × ValidatorIndex × Gwei)}
    (fold : transfers.foldlM (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) pre =
      .ok first) :
    upgradeValidatorRegistrations first = upgradeValidatorRegistrations pre := by
  have positions : MergePositions (getCurrentEpoch pre) pre first :=
    (applyUpgradeConsolidations_invariant (MergePositions (getCurrentEpoch pre) pre)
      (fun _ _ _ _ _ _ _ _ _ _ _ held inc dec found _ _ set =>
        held.trans (.source_step inc dec found set)) (.refl _ pre) fold).1
  have pubkeys : first.validators.data.toList.map (·.pubkey) =
      pre.validators.data.toList.map (·.pubkey) := by
    refine List.ext_getElem (by simp [positions.1]) fun i inFirst inPre => ?_
    simp only [List.length_map, Array.length_toList] at inFirst inPre
    obtain ⟨w, found, keep⟩ := positions.2.2 i _ (Array.getElem?_eq_getElem inPre)
    simp only [List.getElem_map, Array.getElem_toList,
      Option.some.inj ((Array.getElem?_eq_getElem inFirst).symm.trans found)]
    exact keep.1
  have legacy : first.validators.data.map (fun v => computeLegacyXmssPubkey v.pubkey.bytes) =
      pre.validators.data.map (fun v => computeLegacyXmssPubkey v.pubkey.bytes) := by
    apply Array.toList_inj.mp
    have same := congrArg
      (List.map fun k : Cryptography.Bls.BLSPubkey => computeLegacyXmssPubkey k.bytes) pubkeys
    simpa [List.map_map, Function.comp_def] using same
  obtain ⟨vs, bs, rfl⟩ : MergeShape pre first :=
    (applyUpgradeConsolidations_invariant (MergeShape pre)
      (fun _ _ _ _ _ _ _ _ _ _ _ held inc dec _ _ _ set => held.trans (.source_step inc dec set))
      (.refl pre) fold).1
  rw [upgradeValidatorRegistrations_eq_filter, upgradeValidatorRegistrations_eq_filter, legacy]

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

/-- A write of one validator with the exits of the one it replaces keeps `ExitsAt`. -/
private theorem ExitsAt.write {e : Epoch} {pre b : BeaconState preset .hegota} {k : Nat}
    {inside : k < b.validators.data.size} {x w : Validator} (held : ExitsAt e pre b)
    (found : b.validators.data[k]? = some x) (exit : w.exitEpoch = x.exitEpoch)
    (withdrawable : w.withdrawableEpoch = x.withdrawableEpoch) :
    ExitsAt e pre (b.putValidator k inside w) := by
  intro i u read
  obtain ⟨y, yFound, rel⟩ := held i u read
  by_cases same : k = i
  · subst same
    obtain rfl := Option.some.inj (yFound.symm.trans found)
    refine ⟨w, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self inside], ?_⟩
    rcases rel with ⟨e1, w1⟩ | ⟨far, e1, w1⟩
    · exact .inl ⟨exit.trans e1, withdrawable.trans w1⟩
    · exact .inr ⟨far, exit.trans e1, withdrawable.trans w1⟩
  · exact ⟨y, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_ne inside same] using yFound, rel⟩

/-- With registered validators unexited, the merge changes an exit only from the far future.

It then sets the exit and the withdrawable epoch to the current epoch.

A consolidation source holds a registration, so it had no exit. -/
theorem mergeConsolidationRegistrations_exits {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    (registered : RegisteredValidatorsEligible.Eligible pre (by decide)) :
    ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      ∃ w, merged.validators.data[i]? = some w ∧ ExitsFromFar (getCurrentEpoch pre) v w := by
  have refl : ExitsAt (getCurrentEpoch pre) pre pre :=
    fun _ v found => ⟨v, found, .inl ⟨rfl, rfl⟩⟩
  refine (mergeConsolidationRegistrations_invariant (ExitsAt (getCurrentEpoch pre) pre) ?_ ?_
    refl ok).1
  · rintro b i v w b' _ held vOk set ⟨⟨wEq, -⟩, -, -⟩
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    exact held.write (getValidator_eq_ok_iff.mp vOk) (by rw [wEq]) (by rw [wEq])
  · intro b source target amount b1 b2 sv bal b' member _ held inc dec svOk _ _ set
    -- The source holds a registration, so it had no exit.
    obtain ⟨r, rIn, -, named, -⟩ := getConsolidationTargets_mem rfl _
      ((appliedConsolidations_sublist pre).subset (mem_appliedConsolidations_of_transfer member))
    obtain ⟨u, uFound, far, -⟩ := registered r rIn
    dsimp only at named
    rw [named] at uFound
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    unfold decreaseBalance at dec
    simp only [bind_ok_iff] at dec
    obtain ⟨_, -, zero⟩ := dec
    obtain ⟨_, rfl⟩ := setBalance_ok zero
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    intro i v read
    obtain ⟨w, wFound, rel⟩ := held i v read
    by_cases same : source.toNat = i
    · subst same
      obtain rfl := Option.some.inj (read.symm.trans uFound)
      -- The balance writes keep the record that the transfer reads.
      have svRead : sv = w := by
        have current := getValidator_eq_ok_iff.mp svOk
        simp only [BeaconState.putBalance] at current
        exact Option.some.inj (current.symm.trans wFound)
      subst svRead
      refine ⟨_, Array.getElem?_eq_getElem (by simpa [BeaconState.putValidator] using inside), ?_⟩
      -- A drained source exits from no exit; one with a remainder keeps its epochs.
      unfold sourceRecord
      split
      · simp [BeaconState.putValidator, ExitsFromFar, far]
      · simpa [BeaconState.putValidator, ExitsFromFar] using rel
    · exact ⟨w, by simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set,
        same] using wFound, rel⟩

/-- The merge keeps the exit epoch of a validator that registered no consolidation.

Only a consolidation source exits in the merge, and the writes of the registrations keep exits. -/
theorem mergeConsolidationRegistrations_exit_of_keyOnly {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) {i : Nat}
    (keyOnly : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat = i → isConsolidationEntry r = false) :
    ∀ v, pre.validators.data[i]? = some v →
      ∃ w, merged.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch := by
  let Kept (b : BeaconState preset .hegota) : Prop := ∀ v, pre.validators.data[i]? = some v →
    ∃ w, b.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch
  have two : Kept merged := by
    refine (mergeConsolidationRegistrations_invariant Kept ?_ ?_
      (fun v found => ⟨v, found, rfl⟩) ok).1
    · rintro b j x w b' _ held xOk set ⟨⟨wEq, -⟩, -, -⟩
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      have xFound := getValidator_eq_ok_iff.mp xOk
      intro v read
      obtain ⟨y, yFound, rel⟩ := held v read
      by_cases same : j.toNat = i
      · subst same
        obtain rfl := Option.some.inj (yFound.symm.trans xFound)
        refine ⟨w, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
          Array.getElem?_set_self inside], ?_⟩
        rw [wEq]
        exact rel
      · exact ⟨y, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
          Array.getElem?_set_ne inside same] using yFound, rel⟩
    · intro b source target amount b1 b2 sv bal b' member _ held inc dec _ _ _ set
      -- The source registered a consolidation, so it is not `i`.
      obtain ⟨r, rIn, entry, named, -⟩ := getConsolidationTargets_mem rfl _
        ((appliedConsolidations_sublist pre).subset (mem_appliedConsolidations_of_transfer member))
      have same : source.toNat ≠ i := by
        intro same
        have key := keyOnly r rIn (by rw [named]; exact same)
        simp [key] at entry
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
      unfold decreaseBalance at dec
      simp only [bind_ok_iff] at dec
      obtain ⟨_, -, zero⟩ := dec
      obtain ⟨_, rfl⟩ := setBalance_ok zero
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      intro v read
      obtain ⟨w, wFound, rel⟩ := held v read
      exact ⟨w, by simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set,
        same] using wFound, rel⟩
  intro v read
  exact two v read

/-- The merge moves each pending consolidation to a new target, or keeps it.

Its source stays. A new target is in the registry and holds a registration before the merge.

From spec 50179bbb9 the merge moves none, so the map is the identity. -/
theorem mergeConsolidationRegistrations_retarget {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    ∃ g : ValidatorIndex → ValidatorIndex,
      (merged.pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data.map
          (fun c => { c with targetIndex := g c.targetIndex }) ∧
      ∀ i, g i = i ∨ ((g i).toNat < pre.validators.data.size ∧
        ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = g i) := by
  obtain ⟨vs, bs, rfl⟩ := MergeShape.merge ok
  exact ⟨id, by simp, fun _ => .inl rfl⟩

/-! ## The merge keeps an effective balance, clears it, or bounds it by the balance -/

/-- The effective balance at a registry position, or zero past its end. -/
private def ebAt {f : Fork} (s : BeaconState preset f) (i : Nat) : Nat :=
  ((s.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- The balance at a registry position, or zero past its end. -/
private def balAt {f : Fork} (s : BeaconState preset f) (i : Nat) : Nat :=
  ((s.balances.data[i]?).map (·.toNat)).getD 0

/-- A write of one validator keeps every balance. -/
private theorem balAt_putValidator {s : BeaconState preset .hegota} {k : Nat}
    (inside : k < s.validators.data.size) (w : Validator) (i : Nat) :
    balAt (s.putValidator k inside w) i = balAt s i :=
  rfl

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

/-- The merge keeps an effective balance, clears it, sets it at most the balance, or lowers it.

That is spec 50179bbb9.

A source exits with no effective balance.

A target takes its merged balance in whole increments, capped.

Every other registered validator's effective balance is capped, so it can only fall. -/
private theorem ebAt_mergeConsolidationRegistrations
    {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) (i : Nat) :
    ebAt merged i = ebAt pre i ∨ ebAt merged i = 0 ∨ ebAt merged i ≤ balAt merged i ∨
      ebAt merged i ≤ ebAt pre i := by
  refine (mergeConsolidationRegistrations_invariant (fun b => ebAt b i = ebAt pre i ∨
      ebAt b i = 0 ∨ ebAt b i ≤ balAt b i ∨ ebAt b i ≤ ebAt pre i) ?_ ?_ (.inl rfl) ok).1
  · -- Each write caps an effective balance, or sets a target's at most its balance.
    rintro b j v w b' _ held vOk set ⟨-, eb, -⟩
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    rw [ebAt_putValidator, balAt_putValidator]
    split
    · rename_i hit
      subst hit
      have vRead := getValidator_eq_ok_iff.mp vOk
      have current : ebAt b j.toNat = v.effectiveBalance.toNat := by
        simp [ebAt, vRead]
      rcases eb with kept | ⟨m, -, -, (⟨-, capped⟩ | ⟨-, bal, balOk, target⟩)⟩
      · rw [current] at held
        rw [kept]
        exact held
      · have le : w.effectiveBalance.toNat ≤ v.effectiveBalance.toNat := by
          rw [capped]
          exact UInt64.le_iff_toNat_le.mp Std.min_le_left
        rw [current] at held
        omega
      · have read := getBalance_eq_ok_iff.mp balOk
        have small : bal % preset.EFFECTIVE_BALANCE_INCREMENT ≤ bal := by
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
          exact Nat.mod_le _ _
        have below := UInt64.le_iff_toNat_le.mp (Std.min_le_left
          (a := bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) (b := m))
        rw [UInt64.toNat_sub_of_le _ _ small] at below
        have le : w.effectiveBalance.toNat ≤ bal.toNat := by rw [target]; omega
        exact .inr (.inr (.inl (by simpa [balAt, read] using le)))
    · exact held
  · -- A transfer leaves the source at most its remainder, and only raises the target's balance.
    intro b source target d b1 b2 sv bal b' _ _ held inc dec _ balOk _ set
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    unfold decreaseBalance at dec
    simp only [bind_ok_iff] at dec
    obtain ⟨cur, -, zero⟩ := dec
    obtain ⟨zInside, rfl⟩ := setBalance_ok zero
    obtain ⟨tInside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    rw [ebAt_putValidator]
    split
    · rename_i hit
      subst hit
      refine .inr (.inr (.inl ?_))
      rw [balAt_putValidator]
      have read := getBalance_eq_ok_iff.mp balOk
      have small : bal % preset.EFFECTIVE_BALANCE_INCREMENT ≤ bal := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
        exact Nat.mod_le _ _
      have below := UInt64.le_iff_toNat_le.mp (Std.min_le_right
        (a := sv.effectiveBalance) (b := bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT))
      rw [UInt64.toNat_sub_of_le _ _ small] at below
      have le : (sourceRecord preset (getCurrentEpoch pre) bal sv).effectiveBalance.toNat ≤
          bal.toNat := by
        unfold sourceRecord
        split <;> (dsimp only; omega)
      simpa [balAt, read] using le
    rename_i other
    have ebSame : ebAt ((b.putBalance target.toNat tInside
        (b.balances.data[target.toNat] + d)).putBalance source.toNat zInside
          (Uint64.saturatingSub cur d)) i = ebAt b i := rfl
    have balRaised : balAt b i ≤ balAt ((b.putBalance target.toNat tInside
        (b.balances.data[target.toNat] + d)).putBalance source.toNat zInside
          (Uint64.saturatingSub cur d)) i := by
      by_cases hit : target.toNat = i
      · subst hit
        have sum : (b.balances.data[target.toNat] + d).toNat =
            b.balances.data[target.toNat].toNat + d.toNat := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt fits
        simp [balAt, BeaconState.putBalance, Array.getElem?_set_ne _ other,
          Array.getElem?_set_self tInside,
          Array.getElem?_eq_getElem tInside, sum]
      · simp [balAt, BeaconState.putBalance, Array.getElem?_set_ne _ other,
          Array.getElem?_set_ne _ hit]
    rw [ebSame]
    rw [balAt_putValidator]
    omega

/-- The upgrade to PQ keeps an effective balance, clears it, or sets it at most the balance.

The merge of consolidation entries clears a source and rewrites a target. -/
private theorem ebAt_upgradeToPq_cases {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) (i : Nat) :
    ebAt (post) i = ebAt (pre) i ∨ ebAt (post) i = 0 ∨
      ebAt (post) i ≤ balAt (post) i ∨ ebAt (post) i ≤ ebAt (pre) i := by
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

/-- The upgrade to PQ keeps an effective balance, clears it, bounds it by the balance, or lowers it.

The merge clears a source's effective balance and sets a target's from its merged balance.

From spec 50179bbb9 it also caps every other registered validator's effective balance. -/
theorem upgradeToPq_effectiveBalance_cases {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) (i : Nat) :
    ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
        ((pre.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 ∨
      ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 = 0 ∨
      ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 ≤
        ((post.balances.data[i]?).map (·.toNat)).getD 0 ∨
      ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 ≤
        ((pre.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 :=
  ebAt_upgradeToPq_cases ok i


/-- The consolidation merge of `pre` keeps the effective balance read at position `i`.

It compares only the two effective-balance reads.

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

end EthLib.Consensus
