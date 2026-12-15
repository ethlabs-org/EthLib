module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# What the registration filter keeps at the upgrade to PQ

From pq-orbit dcf80de99 the upgrade to PQ removes the unfinalized registrations and nothing else.

There is no consolidation merge: the filter keeps the validators, the balances and every queue.

The relations `MergeKeep`, `MergePositions` and `ExitsFromFar` and the read `MergeKeepsAt` stay.

They described the merge that pq-orbit dcf80de99 removes, and the filter meets them reflexively.

Their readers keep their statements; pq-orbit-swarm task 393 strips them.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset}

/-- A balance in whole increments, up to the PQ cap; unused since pq-orbit dcf80de99. -/
abbrev mergedEffective (preset : Preset) (b : Gwei) : Gwei :=
  min (b - b % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE_PQ

/-- With the PQ cap a whole number of increments, so is `mergedEffective`. -/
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

/-- What the registration filter keeps of one validator, at the current epoch `e`: all of it.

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

/-- The filter keeps the sizes of the registry and the balances, and relates each validator. -/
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

/-- The filter writes only the registrations, so it keeps every position. -/
theorem removeUnfinalizedRegistrations_positions {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) :
    MergePositions (getCurrentEpoch pre) pre merged := by
  subst ok
  exact ⟨rfl, rfl, fun _ v found => ⟨v, found, .refl _ v⟩⟩

/-- The filter keeps the current epoch. -/
theorem removeUnfinalizedRegistrations_epoch {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) :
    getCurrentEpoch merged = getCurrentEpoch pre := by
  subst ok
  rfl

/-- The filter writes the validator and builder registrations only. -/
theorem removeUnfinalizedRegistrations_shape {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) :
    ∃ vs bs registrations builderRegistrations consolidations withdrawals, merged = { pre with
      validators := vs, balances := bs, validatorPqRegistrations := registrations,
      builderPqRegistrations := builderRegistrations,
      pendingConsolidations := consolidations, pendingPartialWithdrawals := withdrawals } := by
  subst ok
  exact ⟨pre.validators, pre.balances, _, _, pre.pendingConsolidations,
    pre.pendingPartialWithdrawals, rfl⟩

/-- The upgrade to PQ carries the exit and consolidation queues of the Heze state.

So does `upgrade_to_pq` at spec 1747ff569 (fork.md); the filter before it writes neither queue. -/
theorem upgradeToPq_departureQueues {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) := by
  obtain ⟨merged, mid, merge, upgraded, rfl⟩ := upgradeToPq_merged ok
  have carried := upgradeToPqMerged_queues upgraded
  obtain ⟨_, _, _, _, _, _, rfl⟩ := removeUnfinalizedRegistrations_shape merge
  exact carried

/-- The filter keeps each pending partial withdrawal and pending consolidation. -/
theorem removeUnfinalizedRegistrations_queues {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) :
    (∀ entry ∈ (merged.pendingPartialWithdrawals (by decide)).data,
      entry ∈ (pre.pendingPartialWithdrawals (by decide)).data ∨
        entry.validatorIndex.toNat < pre.validators.data.size) ∧
    ∀ entry ∈ (merged.pendingConsolidations (by decide)).data,
      entry ∈ (pre.pendingConsolidations (by decide)).data ∨
        entry.targetIndex.toNat < pre.validators.data.size := by
  subst ok
  exact ⟨fun _ member => .inl member, fun _ member => .inl member⟩

/-- The upgrade to PQ keeps the size of the registry. -/
theorem upgradeToPq_validators_size {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.validators.data.size = pre.validators.data.size := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  exact (computeValidators_spec (upgradeToPq_validators ok merge)).1.trans
    (removeUnfinalizedRegistrations_positions merge).1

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

/-- At the upgrade to PQ, a validator with no exit gets none, or exits at the upgrade epoch. -/
theorem upgradeToPq_exit_of_far {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    {u w : Validator} (before : pre.validators.data[i]? = some u)
    (later : post.validators.data[i]? = some w) (far : u.exitEpoch = FAR_FUTURE_EPOCH) :
    w.exitEpoch = FAR_FUTURE_EPOCH ∨ w.exitEpoch = getCurrentEpoch pre := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok merge)
  subst merge
  obtain ⟨inMerged, rfl⟩ := Array.getElem?_eq_some_iff.mp before
  obtain ⟨inPost, rfl⟩ := Array.getElem?_eq_some_iff.mp later
  obtain ⟨_, role, eq⟩ := each i inMerged inPost
  rw [eq, upgradePqKeys_exitEpoch]
  have exit := upgradePqValidator_exit role
  change _ = pre.validators.data[i].exitEpoch ∨ _ at exit
  rw [far, min_far] at exit
  exact exit

/-- Each registration after the filter was a registration before it. -/
theorem removeUnfinalizedRegistrations_registrations {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) :
    ∀ r ∈ (merged.validatorPqRegistrations (by decide)).data,
      r ∈ (pre.validatorPqRegistrations (by decide)).data := by
  subst ok
  exact fun _ member => (Array.mem_filter.mp member).1

/-- The filter keeps the public key at every position. -/
theorem removeUnfinalizedRegistrations_pubkeys {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) :
    merged.validators.data.toList.map (·.pubkey) = pre.validators.data.toList.map (·.pubkey) := by
  subst ok
  rfl

/-- The exit and withdrawable epochs at a position: kept, or set to `e` from no exit. -/
def ExitsFromFar (e : Epoch) (v w : Validator) : Prop :=
  (w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch) ∨
    (v.exitEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = e ∧ w.withdrawableEpoch = e)

/-- The filter keeps every exit and withdrawable epoch. -/
theorem removeUnfinalizedRegistrations_exits {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) :
    ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      ∃ w, merged.validators.data[i]? = some w ∧ ExitsFromFar (getCurrentEpoch pre) v w := by
  subst ok
  exact fun _ v found => ⟨v, found, .inl ⟨rfl, rfl⟩⟩

/-- The filter keeps the exit epoch of every validator. -/
theorem removeUnfinalizedRegistrations_exit {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) {i : Nat} :
    ∀ v, pre.validators.data[i]? = some v →
      ∃ w, merged.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch := by
  subst ok
  exact fun v found => ⟨v, found, rfl⟩

/-- The filter keeps every pending consolidation and its target. -/
theorem removeUnfinalizedRegistrations_consolidations {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) :
    (merged.pendingConsolidations (by decide)).data =
      (pre.pendingConsolidations (by decide)).data := by
  subst ok
  rfl

/-- The filter moves no pending consolidation: its target map is the identity. -/
theorem removeUnfinalizedRegistrations_retarget {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) :
    ∃ g : ValidatorIndex → ValidatorIndex,
      (merged.pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data.map
          (fun c => { c with targetIndex := g c.targetIndex }) ∧
      ∀ i, g i = i ∨ ((g i).toNat < pre.validators.data.size ∧
        ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = g i) := by
  subst ok
  exact ⟨id, (Array.map_id _).symm, fun _ => .inl rfl⟩

/-! ## The upgrade keeps an effective balance -/

/-- The effective balance at a registry position, or zero past its end. -/
private def ebAt {f : Fork} (s : BeaconState preset f) (i : Nat) : Nat :=
  ((s.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- The balance at a registry position, or zero past its end. -/
private def balAt {f : Fork} (s : BeaconState preset f) (i : Nat) : Nat :=
  ((s.balances.data[i]?).map (·.toNat)).getD 0

/-- The upgrade to PQ carries the effective balances and the balances of the filtered state. -/
private theorem ebAt_balAt_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) (i : Nat) :
    ebAt post i = ebAt pre i ∧ balAt post i = balAt pre i := by
  obtain ⟨merged, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok mergeOk
  have balances := upgradeToPq_balances ok mergeOk
  subst mergeOk
  have sizes := (computeValidators_spec computed).1
  refine ⟨?_, by simp [balAt, balances]⟩
  change ebAt post i = ebAt (removeUnfinalizedRegistrations pre) i
  by_cases inside : i < (removeUnfinalizedRegistrations pre).validators.data.size
  · have kept := (computeValidators_kept computed i inside (sizes ▸ inside)).2.1
    simp [ebAt, Array.getElem?_eq_getElem inside,
      Array.getElem?_eq_getElem (sizes ▸ inside : i < post.validators.data.size), kept]
  · have outside : post.validators.data.size ≤ i := by omega
    simp [ebAt, Array.getElem?_eq_none outside, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- The upgrade to PQ keeps an effective balance, clears it, or sets it at most the balance.

From pq-orbit dcf80de99 it keeps every effective balance, so the first case always holds. -/
theorem upgradeToPq_effectiveBalance_cases {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) (i : Nat) :
    ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
        ((pre.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 ∨
      ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 = 0 ∨
      ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 ≤
        ((post.balances.data[i]?).map (·.toNat)).getD 0 :=
  .inl (ebAt_balAt_upgradeToPq ok i).1

/-- The registration filter of `pre` keeps the effective balance read at position `i`.

It compares only the two effective-balance reads.

It read the consolidation merge, which pq-orbit dcf80de99 removes.

It now always holds (`mergeKeepsAt_always`).
-/
def MergeKeepsAt (pre : BeaconState preset .hegota) (i : Nat) : Prop :=
  ∀ merged, removeUnfinalizedRegistrations pre = merged →
    ((merged.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ((pre.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- Every position keeps its effective balance at the upgrade: no merge exception remains. -/
theorem mergeKeepsAt_always (pre : BeaconState preset .hegota) (i : Nat) : MergeKeepsAt pre i := by
  rintro _ rfl
  rfl

/-- The upgrade to PQ keeps the effective balance at a position whose filter keeps it. -/
theorem upgradeToPq_effectiveBalance_of_mergeKeepsAt {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) {i : Nat} (_keeps : MergeKeepsAt pre i) :
    ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ((pre.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 :=
  (ebAt_balAt_upgradeToPq ok i).1

/-- The upgrade to PQ keeps every effective balance. -/
theorem upgradeToPq_effectiveBalance {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) (i : Nat) :
    ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ((pre.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 :=
  (ebAt_balAt_upgradeToPq ok i).1

/-- `mergedEffective` as a number. -/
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

/-- The filter leaves each position as it was. -/
theorem removeUnfinalizedRegistrations_rounded {pre merged : BeaconState preset .hegota}
    (ok : removeUnfinalizedRegistrations pre = merged) (i : Nat) :
    (merged.validators.data[i]? = pre.validators.data[i]? ∧
        merged.balances.data[i]? = pre.balances.data[i]?) ∨
      ∃ w b, merged.validators.data[i]? = some w ∧ merged.balances.data[i]? = some b ∧
        w.effectiveBalance = mergedEffective preset b := by
  subst ok
  exact .inl ⟨rfl, rfl⟩

/-- Where the filter changes an effective balance, the upgrade to PQ rounds the balance to it.

The filter changes none (`mergeKeepsAt_always`), so this holds vacuously. -/
theorem upgradeToPq_effectiveBalance_rounded {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (_ok : upgradeToPq config pre = .ok post) {i : Nat} (changed : ¬ MergeKeepsAt pre i) :
    ∃ w b, post.validators.data[i]? = some w ∧ post.balances.data[i]? = some b ∧
      w.effectiveBalance = mergedEffective preset b :=
  absurd (mergeKeepsAt_always pre i) changed

end EthLib.Consensus
