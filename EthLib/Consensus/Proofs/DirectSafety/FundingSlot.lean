module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.DirectSafety.FundingEpoch
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts

/-!
# Funding across a slot

One slot conserves the funded stake and the deposit carry.

An upgrade can lower the funded stake, and from PQ raise it by the balance its merge moves.

The exceptions are the credits recorded by the replay, which include that merge, and, at an epoch
boundary, one epoch of churn.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

private theorem funding_slot_increment {fork : Fork} (s : BeaconState preset fork)
    (next : Slot) (later : s.slot.toNat ≤ next.toNat) :
    fundedStake ⟨fork, { s with slot := next }⟩ ≤ fundedStake ⟨fork, s⟩ := by
  rw [← fundingPotential_eq, ← fundingPotential_eq]
  -- Advancing the epoch can remove support, but cannot create support for an unchanged validator.
  have bound := fundingPotential_change (fundingSources s) (fundingSources s) (fun _ => 0)
    (s := s) (t := { s with slot := next }) rfl
    (.of_data rfl) (by
      simp only [getCurrentEpoch_toNat]
      exact Nat.div_le_div_right later)
    (fun _ h => Or.inl h) (by intro i; simp [effectiveAt, actualBalanceAt])
  simpa [fundingSources] using bound

/-- A step that lowers the funding at each position does not raise the funded stake.

It must keep the lifecycles, the slot and the pending consolidations. -/
private theorem funding_lowered {fork : Fork} {s t : BeaconState preset fork}
    (size : t.validators.data.size = s.validators.data.size) (life : RegistryLifecycle s t)
    (slot : t.slot = s.slot) (queue : t.pendingConsolidations = s.pendingConsolidations)
    (lowered : ∀ i, max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i)) :
    fundedStake ⟨fork, t⟩ ≤ fundedStake ⟨fork, s⟩ := by
  have sources : fundingSources t = fundingSources s := by
    unfold fundingSources
    rw [queue]
  rw [← fundingPotential_eq, ← fundingPotential_eq]
  simpa using fundingPotential_change (fundingSources t) (fundingSources s) (fun _ => 0) size
    life (by simp [getCurrentEpoch, slot]) (fun _ h => Or.inl (sources ▸ h))
    (fun i => by simpa using lowered i)

/-- Queueing a validator that is not yet active empties its balance and its effective balance. -/
private theorem funding_queuePreActivation {s t : BeaconState preset .pectra}
    {index : ValidatorIndex} (ok : queuePreActivation s (by decide) index = .ok t) :
    fundedStake ⟨.pectra, t⟩ ≤ fundedStake ⟨.pectra, s⟩ := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, setBalance, _, setValidator, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok setBalance
  have life := RegistryLifecycle.setValidator (state := s.putBalance _ _ 0) found setValidator
    ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨inside, rfl⟩ := setValidator_ok setValidator
  refine funding_lowered (by simp [BeaconState.putValidator, BeaconState.putBalance])
    ⟨life.size_le, life.validators⟩ rfl rfl ?_
  intro i
  by_cases same : i = index.toNat
  · subst i
    simp [effectiveAt, actualBalanceAt, BeaconState.putValidator, BeaconState.putBalance,
      Serialization.Ssz.RootedForkList.data_set]
  · simp [effectiveAt, actualBalanceAt, BeaconState.putValidator, BeaconState.putBalance,
      Serialization.Ssz.RootedForkList.data_set, Ne.symm same]

/-- Queueing the excess of a compounding validator lowers only its balance. -/
private theorem funding_queueCompoundingExcess {s t : BeaconState preset .pectra} {index : Nat}
    (ok : queueCompoundingExcess s (by decide) index = .ok t) :
    fundedStake ⟨.pectra, t⟩ ≤ fundedStake ⟨.pectra, s⟩ := by
  unfold queueCompoundingExcess at ok
  split at ok
  · split at ok
    · obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps (liftAccessor_ok.mp ok)
      have frame := run.result_writes
      have old := getBalance_eq_ok_iff.mp run.balanceOk
      refine funding_lowered (by rw [frame]) (.of_data (by rw [frame])) (by rw [frame])
        (by rw [frame]) fun i => ?_
      have effective : effectiveAt ⟨.pectra, run.result⟩ i = effectiveAt ⟨.pectra, s⟩ i := by
        rw [frame]
        rfl
      rw [effective]
      apply max_le_max_left
      -- The balance at the index becomes `min b MIN_ACTIVATION_BALANCE`, and every other stays.
      simp only [actualBalanceAt, run.getElem?_balances_result]
      split
      · rename_i same
        subst same
        rw [old]
        simp only [Option.map_some, Option.getD_some]
        apply UInt64.le_iff_toNat_le.mp
        rw [UInt64.min_def]
        split
        · exact UInt64.le_refl _
        · rename_i notLe
          exact UInt64.le_of_lt (UInt64.not_le.mp notLe)
      · exact Nat.le_refl _
    · cases ok
      exact Nat.le_refl _
  · cases ok
    exact Nat.le_refl _

/-- The upgrade to Electra does not raise the funded stake.

It empties the balance of each validator that is not yet active, and lowers compounding balances.

It queues both amounts as pending deposits, which the Electra deposit churn later spends. -/
private theorem funding_upgradeToElectra {s : BeaconState preset .dencun}
    {t : BeaconState preset .pectra} (ok : upgradeToElectra config s = .ok t) :
    fundedStake ⟨.pectra, t⟩ ≤ fundedStake ⟨.dencun, s⟩ := by
  have fold {α : Type} {f : BeaconState preset .pectra → α →
      Except TransitionError (BeaconState preset .pectra)}
      (step : ∀ a x b, f a x = .ok b → fundedStake ⟨.pectra, b⟩ ≤ fundedStake ⟨.pectra, a⟩)
      {xs : List α} {a b : BeaconState preset .pectra} (ok : xs.foldlM f a = .ok b) :
      fundedStake ⟨.pectra, b⟩ ≤ fundedStake ⟨.pectra, a⟩ :=
    foldlM_ok_rel (fun a b => fundedStake ⟨.pectra, b⟩ ≤ fundedStake ⟨.pectra, a⟩)
      (fun _ => Nat.le_refl _) (fun one two => two.trans one) step ok
  simp only [upgradeToElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, _, _, _, _, _, first, last⟩ := ok
  refine (fold (fun _ _ _ => funding_queueCompoundingExcess) last).trans
    ((fold (fun _ _ _ => funding_queuePreActivation) first).trans (Nat.le_of_eq ?_))
  -- The carried state has the same registry, balances and slot, and no pending consolidation.
  simp [fundedStake, effectiveAt, actualBalanceAt, getCurrentEpoch, carryFields, carryRooted,
    carryList, (by decide : ¬ Fork.pectra ≤ Fork.dencun)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro _ _
  congr 1
  exact propext (or_congr_right (and_congr decide_eq_true_iff.symm decide_eq_true_iff.symm))

/-- The funded-stake test counts exactly the validators that have not exited. -/
private theorem funding_counted_eq (v : Validator) (e : Epoch) :
    (isActiveValidator v e || (decide (e < v.activationEpoch) && decide (e < v.exitEpoch))) =
      decide (e < v.exitEpoch) := by
  by_cases exited : e < v.exitEpoch
  · by_cases future : e < v.activationEpoch
    · simp [isActiveValidator, exited, future]
    · simp [isActiveValidator, exited, future, UInt64.not_lt.mp future]
  · simp [isActiveValidator, exited]

/-- A successful upgrade of a merged Heze state carries the pending consolidations. -/
private theorem upgradeToPqMerged_consolidations {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    (post.pendingConsolidations (by decide)).data =
      (pre.pendingConsolidations (by decide)).data := by
  unfold upgradeToPqMerged at ok
  obtain ⟨_, _, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    rfl
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

/-- A merge target's effective balance is at most the balance it is read from. -/
private theorem mergedEffective_le (b : Gwei) :
    (mergedEffective preset b).toNat ≤ b.toNat := by
  unfold mergedEffective
  have le : b % preset.EFFECTIVE_BALANCE_INCREMENT ≤ b := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  have sub : (b - b % preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ le]
    omega
  exact Nat.le_trans (UInt64.le_iff_toNat_le.mp Std.min_le_left) sub

/-- What the merge keeps at each position, against the Heze state at epoch `e`.

`MergeKeep` holds, and the effective balance is kept or at most the balance. -/
private def MergeBound (e : Epoch) (pre b : BeaconState preset .hegota) : Prop :=
  b.validators.data.size = pre.validators.data.size ∧
    ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      ∃ w, b.validators.data[i]? = some w ∧ MergeKeep (preset := preset) e v w ∧
        (w.effectiveBalance = v.effectiveBalance ∨
          w.effectiveBalance.toNat ≤ actualBalanceAt ⟨.hegota, b⟩ i)

private theorem MergeBound.refl (e : Epoch) (pre : BeaconState preset .hegota) :
    MergeBound e pre pre :=
  ⟨rfl, fun _ v found => ⟨v, found, .refl e v, .inl rfl⟩⟩

/-- Raising a balance keeps the bound: it changes no validator and lowers no balance. -/
private theorem MergeBound.increaseBalance {e : Epoch} {pre b b1 : BeaconState preset .hegota}
    {target : ValidatorIndex} {d : Gwei} (held : MergeBound e pre b)
    (inc : Consensus.increaseBalance b target d = .ok b1) : MergeBound e pre b1 := by
  have raised := actualBalanceAt_increaseBalance (fork := .hegota) inc
  have same : b1.validators = b.validators := by
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    rfl
  refine ⟨by rw [same]; exact held.1, fun i v found => ?_⟩
  obtain ⟨w, wFound, keep, eff⟩ := held.2 i v found
  refine ⟨w, by rw [same]; exact wFound, keep, ?_⟩
  rcases eff with kept | le
  · exact .inl kept
  · exact .inr (by rw [raised i]; omega)

/-- A merge of one source keeps the bound: the source exits with nothing. -/
private theorem MergeBound.source_step {e : Epoch} {pre b b1 b2 b3 : BeaconState preset .hegota}
    {target source : ValidatorIndex} {d : Gwei} {sv : Validator} (held : MergeBound e pre b)
    (found : getValidator b source = .ok sv)
    (inc : Consensus.increaseBalance b target d = .ok b1)
    (zero : b1.setBalance source 0 = .ok b2)
    (set : b2.setValidator source
      { sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e } = .ok b3) :
    MergeBound e pre b3 := by
  have one := held.increaseBalance inc
  have read : b1.validators.data[source.toNat]? = some sv := by
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    exact getValidator_eq_ok_iff.mp found
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  refine ⟨by simpa [BeaconState.putValidator, BeaconState.putBalance] using one.1,
    fun i v atPre => ?_⟩
  obtain ⟨w, wFound, keep, eff⟩ := one.2 i v atPre
  by_cases here : source.toNat = i
  · subst here
    rw [read, Option.some.injEq] at wFound
    subst wFound
    refine ⟨{ sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e },
      by simp [BeaconState.putValidator, BeaconState.putBalance], keep.trans
      ⟨rfl, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩, .inr (.inl rfl)⟩, .inr (by simp)⟩
  · refine ⟨w, by simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set,
      here] using wFound, keep, ?_⟩
    rcases eff with kept | le
    · exact .inl kept
    · refine .inr ?_
      simpa [actualBalanceAt, BeaconState.putValidator, BeaconState.putBalance,
        Array.getElem?_set, here] using le

/-- Writing a target from its balance keeps the bound, with any validator the merge relates. -/
private theorem MergeBound.setTarget {e : Epoch} {pre b b' : BeaconState preset .hegota}
    {target : ValidatorIndex} {bal : Gwei} {tv w : Validator} (held : MergeBound e pre b)
    (balOk : getBalance b target = .ok bal) (found : getValidator b target = .ok tv)
    (keep : MergeKeep (preset := preset) e tv w) (le : w.effectiveBalance.toNat ≤ bal.toNat)
    (set : b.setValidator target w = .ok b') : MergeBound e pre b' := by
  have read := getValidator_eq_ok_iff.mp found
  have balRead := getBalance_eq_ok_iff.mp balOk
  obtain ⟨_, rfl⟩ := setValidator_ok set
  refine ⟨by simpa [BeaconState.putValidator] using held.1, fun i v atPre => ?_⟩
  obtain ⟨u, uFound, keepU, eff⟩ := held.2 i v atPre
  have balances : actualBalanceAt ⟨.hegota, b.putValidator target.toNat ‹_› w⟩ i =
      actualBalanceAt ⟨.hegota, b⟩ i := by
    simp [actualBalanceAt, BeaconState.putValidator]
  by_cases here : target.toNat = i
  · subst here
    rw [read, Option.some.injEq] at uFound
    subst uFound
    refine ⟨w, by simp [BeaconState.putValidator], keepU.trans keep, .inr ?_⟩
    rw [balances]
    simpa [actualBalanceAt, balRead] using le
  · refine ⟨u, by simpa [BeaconState.putValidator, Array.getElem?_set, here] using uFound,
      keepU, ?_⟩
    rw [balances]
    exact eff

private theorem MergeBound.target {e : Epoch} {pre b b' : BeaconState preset .hegota}
    {target : ValidatorIndex} {bal : Gwei} {tv : Validator} (held : MergeBound e pre b)
    (balOk : getBalance b target = .ok bal) (found : getValidator b target = .ok tv)
    (set : b.setValidator target { tv with effectiveBalance := mergedEffective preset bal } =
      .ok b') : MergeBound e pre b' :=
  held.setTarget (w := { tv with effectiveBalance := mergedEffective preset bal }) balOk found
    ⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, .inr (.inr ⟨bal, rfl⟩)⟩
    (mergedEffective_le (preset := preset) bal) set

private theorem MergeBound.target_stored {e : Epoch} {pre b b' : BeaconState preset .hegota}
    {target : ValidatorIndex} {bal : Gwei} {tv : Validator} (held : MergeBound e pre b)
    (balOk : getBalance b target = .ok bal) (found : getValidator b target = .ok tv)
    (set : b.setValidator target (setMaxEffectiveBalance preset
      { tv with effectiveBalance := mergedEffective preset bal } preset.MAX_EFFECTIVE_BALANCE_PQ) =
      .ok b') : MergeBound e pre b' :=
  held.setTarget (w := setMaxEffectiveBalance preset
      { tv with effectiveBalance := mergedEffective preset bal } preset.MAX_EFFECTIVE_BALANCE_PQ)
    balOk found ⟨rfl, rfl, rfl, rfl, by simp [setMaxEffectiveBalance],
    .inl ⟨rfl, rfl⟩, .inr (.inr ⟨bal, rfl⟩)⟩ (mergedEffective_le (preset := preset) bal) set

/-- The merge at the upgrade to PQ keeps the bound at every position. -/
private theorem mergeBound_of {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    MergeBound (getCurrentEpoch pre) pre merged := by
  unfold mergeConsolidationRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨epoch, epochOk, ok⟩ := ok
  have epochEq : epoch = getCurrentEpoch pre := by
    simp only [liftArith, mapError_ok_iff, Uint64.divChecked] at epochOk
    split at epochOk
    · cases epochOk
    · cases epochOk
      rfl
  subst epochEq
  obtain ⟨⟨first, targetOf⟩, firstFold, ok⟩ := ok
  obtain ⟨second, secondFold, ok⟩ := ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  have one : MergeBound (getCurrentEpoch pre) pre first := by
    refine foldlM_ok_invariant
      (fun (bt : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) =>
        MergeBound (getCurrentEpoch pre) pre bt.1) ?_ (b := (pre, []))
      (.refl _ pre) firstFold
    intro ⟨b, t⟩ registration ⟨b', t'⟩ held step
    unfold mergeConsolidationEntry at step
    dsimp only at held step ⊢
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | exact held
      | exact held.source_step (by assumption) (by assumption) (by assumption) (by assumption)
  have two : MergeBound (getCurrentEpoch pre) pre second := by
    refine foldlM_ok_invariant (fun b => MergeBound (getCurrentEpoch pre) pre b) ?_ one
      secondFold
    intro b target b' held step
    unfold setTargetEffectiveBalance at step
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | exact held.target_stored (by assumption) (by assumption) (by assumption)
      | exact held.target (by assumption) (by assumption) (by assumption)
  exact two

/-- A kept count, or one at most its new balance, rises by at most the balance rise. -/
private theorem max_le_max_add {a b c d : Nat} (le : a = c ∨ a ≤ b) :
    max a b ≤ max c d + (b - d) := by
  rcases le with rfl | le <;> simp only [Nat.max_def] <;> split <;> split <;> omega

/-- The merge raises the funded stake by at most the balance it credits.

A position counted after the merge was counted before: the merge keeps every activation, and an
exit it writes is at the current epoch. Its count of `max(effective, balance)` rises by at most
its balance rise, since a written effective balance is at most the balance. -/
private theorem funding_merge {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    fundedStake ⟨.hegota, merged⟩ ≤ fundedStake ⟨.hegota, pre⟩ +
      ∑ i ∈ Finset.range merged.balances.data.size,
        (actualBalanceAt ⟨.hegota, merged⟩ i - actualBalanceAt ⟨.hegota, pre⟩ i) := by
  have bound := mergeBound_of ok
  have epochEq := mergeConsolidationRegistrations_epoch ok
  obtain ⟨g, retargeted, -⟩ := mergeConsolidationRegistrations_retarget ok
  have sources : ∀ i, (fundingSources merged).any (fun c => c.sourceIndex.toNat == i) =
      (fundingSources pre).any (fun c => c.sourceIndex.toNat == i) := by
    intro i
    simp only [fundingSources, (by decide : Fork.pectra ≤ Fork.hegota), ↓reduceDIte, retargeted,
      Array.toList_map, List.any_map, Function.comp_def]
  rw [← fundingPotential_eq, ← fundingPotential_eq]
  unfold fundingPotential
  rw [bound.1, epochEq]
  let diff := fun i =>
    actualBalanceAt ⟨.hegota, merged⟩ i - actualBalanceAt ⟨.hegota, pre⟩ i
  calc _ ≤ ∑ i ∈ Finset.range pre.validators.data.size,
        (((pre.validators.data[i]?).map fun v =>
          if isActiveValidator v (getCurrentEpoch pre) ||
              (decide (getCurrentEpoch pre < v.activationEpoch) &&
                decide (getCurrentEpoch pre < v.exitEpoch)) ||
              (fundingSources pre).any (fun c => c.sourceIndex.toNat == i) then
            max (effectiveAt ⟨.hegota, pre⟩ i) (actualBalanceAt ⟨.hegota, pre⟩ i)
          else 0).getD 0 + diff i) := by
        apply Finset.sum_le_sum
        intro i _
        cases found : pre.validators.data[i]? with
        | none =>
          have none : merged.validators.data[i]? = none := Array.getElem?_eq_none (by
            rw [bound.1]
            exact Array.getElem?_eq_none_iff.mp found)
          simp [none]
        | some v =>
          obtain ⟨w, wFound, ⟨-, -, activation, -, -, exits, -⟩, eff⟩ := bound.2 i v found
          have effM : effectiveAt ⟨.hegota, merged⟩ i = w.effectiveBalance.toNat := by
            simp [effectiveAt, wFound]
          have effP : effectiveAt ⟨.hegota, pre⟩ i = v.effectiveBalance.toNat := by
            simp [effectiveAt, found]
          simp only [wFound, Option.map_some, Option.getD_some, sources i, effM, effP]
          split
          · rename_i counted
            have before : (isActiveValidator v (getCurrentEpoch pre) ||
                (decide (getCurrentEpoch pre < v.activationEpoch) &&
                  decide (getCurrentEpoch pre < v.exitEpoch)) ||
                (fundingSources pre).any (fun c => c.sourceIndex.toNat == i)) = true := by
              rcases exits with ⟨exitSame, -⟩ | ⟨exitNow, -⟩
              · simpa only [isActiveValidator, activation, exitSame] using counted
              · simp only [isActiveValidator, activation, exitNow] at counted
                simp at counted
                simp [counted]
            simp only [before, ↓reduceIte, diff]
            exact max_le_max_add (eff.imp (congrArg UInt64.toNat) id)
          · exact Nat.zero_le _
    _ = _ + ∑ i ∈ Finset.range pre.validators.data.size, diff i := Finset.sum_add_distrib
    _ ≤ _ := by
        apply Nat.add_le_add_left
        -- Past the merged balances each difference is zero.
        have restrict : ∑ i ∈ Finset.range pre.validators.data.size, diff i =
            ∑ i ∈ Finset.range pre.validators.data.size ∩
              Finset.range merged.balances.data.size, diff i := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro i inside outside
          have beyond : merged.balances.data.size ≤ i := by
            simp only [Finset.mem_inter, Finset.mem_range, not_and, not_lt] at outside
            exact outside (Finset.mem_range.mp inside)
          simp [diff, actualBalanceAt, Array.getElem?_eq_none beyond]
        rw [restrict]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun _ _ _ => Nat.zero_le _)

/-- The upgrade of a merged Heze state keeps the balances and effective balances, and only
brings exits forward. So it does not raise the funded stake. -/
private theorem funding_upgradeMerged {pre merged : BeaconState preset .hegota}
    {t : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok t)
    (mergeOk : mergeConsolidationRegistrations pre = .ok merged) (slot : t.slot = merged.slot) :
    fundedStake ⟨.pq, t⟩ ≤ fundedStake ⟨.hegota, merged⟩ := by
  rw [← fundingPotential_eq, ← fundingPotential_eq]
  have computed := upgradeToPq_validators ok mergeOk
  have size := (computeValidators_spec computed).1
  have balances := upgradeToPq_balances ok mergeOk
  have consolidations : (t.pendingConsolidations (by decide)).data =
      (merged.pendingConsolidations (by decide)).data := by
    obtain ⟨merged', mid, mergeOk', upgraded, restarted⟩ := upgradeToPq_merged ok
    rw [mergeOk, Except.ok.injEq] at mergeOk'
    subst mergeOk'
    obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
    exact upgradeToPqMerged_consolidations (post := mid) upgraded
  have sources : fundingSources t = fundingSources merged := by
    simp only [fundingSources, (by decide : Fork.pectra ≤ Fork.pq),
      (by decide : Fork.pectra ≤ Fork.hegota), ↓reduceDIte, consolidations]
  have epoch : getCurrentEpoch t = getCurrentEpoch merged := by simp [getCurrentEpoch, slot]
  rw [sources]
  unfold fundingPotential
  rw [size]
  apply Finset.sum_le_sum
  intro i member
  have inside := Finset.mem_range.mp member
  have outside : i < t.validators.data.size := by rw [size]; exact inside
  obtain ⟨-, -, effective, -⟩ := computeValidators_kept computed i inside outside
  have upgraded := upgradePqValidator_eq ((computeValidators_spec computed).2 i inside outside)
  have exitLe : t.validators.data[i].exitEpoch ≤ merged.validators.data[i].exitEpoch := by
    rw [upgraded]
    -- A registered validator keeps its exit, and any other keeps it or brings it forward.
    split
    · split
      · exact UInt64.le_refl _
      · exact UInt64.le_refl _
    split
    · exact UInt64.le_refl _
    · exact Std.min_le_left
  have found : merged.validators.data[i]? = some merged.validators.data[i] := by simp [inside]
  have read : t.validators.data[i]? = some t.validators.data[i] := by simp [outside]
  have actual : actualBalanceAt ⟨.pq, t⟩ i = actualBalanceAt ⟨.hegota, merged⟩ i := by
    simp [actualBalanceAt, balances]
  have eff : effectiveAt ⟨.pq, t⟩ i = effectiveAt ⟨.hegota, merged⟩ i := by
    simp [effectiveAt, found, read, effective]
  simp only [found, read, Option.map_some, Option.getD_some, funding_counted_eq, epoch, actual,
    eff]
  split
  · rename_i counted
    have prior : (decide (getCurrentEpoch merged < merged.validators.data[i].exitEpoch) ||
        (fundingSources merged).any (fun c => c.sourceIndex.toNat == i)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at counted ⊢
      rcases counted with unexited | queued
      · exact .inl (UInt64.lt_of_lt_of_le unexited exitLe)
      · exact .inr queued
    simp only [prior, ↓reduceIte, le_refl]
  · exact Nat.zero_le _

/-- The upgrade to PQ raises the funded stake by at most the balance its merge credits. -/
private theorem funding_upgradeToPq {s : BeaconState preset .hegota}
    {t : BeaconState preset .pq} (ok : upgradeToPq config s = .ok t) (slot : t.slot = s.slot) :
    fundedStake ⟨.pq, t⟩ ≤ fundedStake ⟨.hegota, s⟩ +
      ∑ i ∈ Finset.range t.balances.data.size,
        (actualBalanceAt ⟨.pq, t⟩ i - actualBalanceAt ⟨.hegota, s⟩ i) := by
  obtain ⟨merged, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  have balances := upgradeToPq_balances ok mergeOk
  have mergedSlot : merged.slot = s.slot := (mergeConsolidationRegistrations_frame mergeOk).1
  have upgraded := funding_upgradeMerged ok mergeOk (slot.trans mergedSlot.symm)
  have merging := funding_merge mergeOk
  have same : ∑ i ∈ Finset.range t.balances.data.size,
      (actualBalanceAt ⟨.pq, t⟩ i - actualBalanceAt ⟨.hegota, s⟩ i) =
      ∑ i ∈ Finset.range merged.balances.data.size,
        (actualBalanceAt ⟨.hegota, merged⟩ i - actualBalanceAt ⟨.hegota, s⟩ i) := by
    rw [show t.balances.data.size = merged.balances.data.size by rw [balances]]
    apply Finset.sum_congr rfl
    intro i _
    simp [actualBalanceAt, balances]
  omega

/-- An upgrade other than to PQ does not raise the funded stake.

It keeps the registry, the balances and the slot.

From Fulu on it also keeps the queue of consolidations. -/
private theorem funding_slot_upgrade_of_ne {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) (heze : s.fork ≠ .hegota) :
    fundedStake t.val ≤ fundedStake s := by
  have slot := (upgradeFrame_upgradeNext ok).slot
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, balances, -⟩ := upgradeToAltair_spec upgraded
    apply Nat.le_of_eq
    simp only at slot
    simp [fundedStake, effectiveAt, actualBalanceAt, getCurrentEpoch, validators, balances, slot,
      (by decide : ¬ Fork.pectra ≤ Fork.altair), (by decide : ¬ Fork.pectra ≤ Fork.phase0)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro _ _
    congr 1
    exact propext (or_congr_right (and_congr decide_eq_true_iff.symm decide_eq_true_iff.symm))
  · subst ok
    exact Nat.le_refl _
  · subst ok
    exact Nat.le_refl _
  · subst ok
    exact Nat.le_refl _
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact funding_upgradeToElectra upgraded
  -- Fulu changes the proposer lookahead, not the funding fields.
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    exact Nat.le_refl _
  -- Onboarding the builders at Gloas changes only the builders and the pending deposits.
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, balances, -⟩ := upgradeToGloas_spec upgraded
    obtain ⟨slotEq, consolidations, -⟩ := upgradeToGloas_kept upgraded
    apply Nat.le_of_eq
    simp [fundedStake, effectiveAt, actualBalanceAt, getCurrentEpoch, validators, balances,
      slotEq, consolidations, (by decide : Fork.pectra ≤ Fork.glamsterdam),
      (by decide : Fork.pectra ≤ Fork.fusaka)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro _ _
    congr 1
    exact propext (or_congr_left (or_congr_right
      (and_congr decide_eq_true_iff.symm decide_eq_true_iff.symm)))
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact Nat.le_refl _
  · exact absurd rfl heze

/-- An upgrade raises the funded stake only at PQ, by at most the balance its merge credits. -/
private theorem funding_slot_upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) :
    fundedStake t.val ≤ fundedStake s +
      if s.fork = .hegota then (⟨.crossing, s, t.val, 0, 0⟩ : BalanceEvent preset).credits
      else 0 := by
  by_cases heze : s.fork = .hegota
  · have slot := (upgradeFrame_upgradeNext ok).slot
    obtain ⟨fork, state⟩ := s
    dsimp only at heze slot
    subst heze
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    simpa only [↓reduceIte, BalanceEvent.credits] using funding_upgradeToPq upgraded slot
  · simp only [heze, ↓reduceIte, Nat.add_zero]
    exact funding_slot_upgrade_of_ne ok heze

/-- The upgrades of a slot raise the funded stake by at most the credits of their replay. -/
private theorem funding_slot_upgrades {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) {crossings : List (BalanceEvent preset)}
    (replay : upgradeBalanceReplay (config := config) (checks := checks) s = .ok crossings)
    (bounded : EventsBounded crossings) :
    fundedStake t ≤ fundedStake s + (crossings.map fundingCredit).sum := by
  fun_induction processUpgrades config checks s generalizing t crossings with
  | case1 s due ih =>
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp ok
    rw [upgradeBalanceReplay] at replay
    simp only [due, ↓reduceIte, nextOk, bind, Except.bind] at replay
    cases restReplay : upgradeBalanceReplay (config := config) (checks := checks) next.val with
    | error e => simp [restReplay] at replay
    | ok rest =>
    simp only [restReplay] at replay
    have step := funding_slot_upgrade nextOk
    have tail : ∀ {head : List (BalanceEvent preset)}, EventsBounded (head ++ rest) →
        EventsBounded rest := fun held event member => held event (List.mem_append_right _ member)
    by_cases merge : s.fork = .hegota
    · -- The merge at PQ is the one crossing that credits, within its limit.
      simp only [merge, ↓reduceIte] at step
      simp only [merge, reduceCtorEq, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at replay
      subst replay
      have head := (bounded _ List.mem_cons_self).1
      have later := ih next restOk restReplay (tail (head := [_]) bounded)
      simp only [BalanceEvent.credits] at head step
      simp only [List.map_cons, List.sum_cons, fundingCredit]
      omega
    · simp only [merge, ↓reduceIte, Nat.add_zero] at step
      by_cases crossing : s.fork = .dencun
      · simp only [crossing, ↓reduceIte] at replay
        split at replay
        · simp only [pure, Except.pure, Except.ok.injEq] at replay
          subst replay
          have later := ih next restOk restReplay (tail (head := [_]) bounded)
          simp only [List.map_cons, List.sum_cons]
          omega
        · simp only [pure, Except.pure, Except.ok.injEq] at replay
          subst replay
          have later := ih next restOk restReplay bounded
          omega
      · simp only [crossing, merge, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at replay
        subst replay
        have later := ih next restOk restReplay bounded
        omega
  | case2 s notDue =>
    cases ok
    exact Nat.le_add_right _ _

/-- Bounds for caching, epochs and upgrades give the funding bound of a slot. -/
theorem funding_slot_of {x y : ForkedBeaconState preset}
    (potential : ForkedBeaconState preset → Nat) {cap : Nat}
    (cachedBound : ∀ {cached}, processSlot x.state = .ok cached →
      potential ⟨x.fork, cached⟩ = potential x)
    (incrementBound : ∀ (s : BeaconState preset x.fork) next,
      s.slot.toNat ≤ next.toNat →
      potential ⟨x.fork, { s with slot := next }⟩ ≤ potential ⟨x.fork, s⟩)
    -- The upgrades raise the potential by at most the credits of their crossings.
    (upgradeBound : ∀ {advanced crossings},
      processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y →
      upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩ =
        .ok crossings →
      potential y ≤ potential ⟨x.fork, advanced⟩ + (crossings.map fundingCredit).sum)
    (epochBound : ∀ {cached epoched}, processSlot x.state = .ok cached →
      (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (getCurrentEpoch y.state).toNat = (getCurrentEpoch cached).toNat + 1 →
      processEpoch config checks cached = .ok epoched →
      ∀ middle added,
        epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, added) →
        potential ⟨x.fork, epoched⟩ + fundingCarry ⟨x.fork, epoched⟩ ≤
          potential ⟨x.fork, cached⟩ + fundingCarry ⟨x.fork, cached⟩ +
            cap + (added.map fundingCredit).sum)
    (ok : advanceSlotAcross config checks x = .ok y)
    (events : List (BalanceEvent preset))
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    potential y + fundingCarry y ≤ potential x + fundingCarry x +
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * cap +
      (events.map fundingCredit).sum := by
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨crossings, crossingOk, _⟩ := upgradeBalanceReplay_bounded upgrades
  have fundedUpgrade := upgradeBound upgrades crossingOk
  have carryUpgrade := depositCarry_processUpgrades upgrades
  change fundingCarry y = fundingCarry ⟨x.fork, advanced⟩ at carryUpgrade
  rw [carryUpgrade]
  have slotUpgrade := processUpgrades_slot upgrades
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advanceOk
  have sum := run.next_toNat
  have nextOk := run.liftedNextOk
  have epochOk := run.epochedOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedFund := cachedBound run.cachedOk
  have cachedCarry : fundingCarry ⟨x.fork, run.cached⟩ = fundingCarry x := by
    rw [cachedEq]; rfl
  have cachedSlot : run.cached.slot = x.state.slot := by rw [cachedEq]
  have epochedSlot : run.epoched.slot = run.cached.slot := by
    obtain ⟨_, epochOk⟩ | ⟨_, same⟩ := epochIfLast_cases epochOk
    · obtain ⟨_, justifiedOk, frame⟩ := processEpoch_frame epochOk
      exact frame.slot.trans (processJustificationAndFinalization_slot justifiedOk)
    · exact congrArg BeaconState.slot same
  have increment := incrementBound run.epoched run.next (by
    rw [epochedSlot, cachedSlot]; omega)
  have finalBound : potential ⟨x.fork, advanced⟩ + fundingCarry ⟨x.fork, advanced⟩ ≤
      potential ⟨x.fork, run.epoched⟩ + fundingCarry ⟨x.fork, run.epoched⟩ := by
    subst advancedEq
    exact Nat.add_le_add_right increment _
  -- Only a boundary slot spends one epoch's churn allowance.
  obtain ⟨last, epochOk⟩ | ⟨notLast, same⟩ := epochIfLast_cases epochOk
  · obtain ⟨middle, updated, added, replay, _⟩ :=
      epochBalanceReplay_result run.cached run.epoched epochOk
    have epochNext : (getCurrentEpoch y.state).toNat = (getCurrentEpoch run.cached).toNat + 1 := by
      have epochs := nextSlot_epoch_of_boundary sum last
      rw [getCurrentEpoch_toNat, slotUpgrade]
      rw [advancedEq]
      simp only [getCurrentEpoch_toNat, cachedSlot]
      exact epochs
    have boundary : (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      rw [← run.next_toNat, ← UInt64.toNat_mod, last]
      rfl
    have bound := epochBound run.cachedOk boundary epochNext epochOk middle added replay
    simp only [Step.balanceEvents, run.cachedOk, nextOk, last, ↓reduceIte,
      replay, advanceOk, crossingOk, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at replayed
    subst events
    have epochDiff : (getCurrentEpoch y.state).toNat -
        (getCurrentEpoch x.state).toNat = 1 := by
      have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch x.state := by
        simp only [getCurrentEpoch, cachedSlot]
      rw [cachedEpoch] at epochNext
      omega
    rw [epochDiff, one_mul, List.map_append, List.sum_append]
    rw [cachedFund, cachedCarry] at bound
    omega
  · simp only [Step.balanceEvents, run.cachedOk, nextOk, notLast, ↓reduceIte, advanceOk,
      crossingOk, bind, Except.bind, pure, Except.pure, Except.ok.injEq, List.nil_append]
      at replayed
    subst events
    rw [same, cachedFund, cachedCarry] at finalBound
    omega

/-- One slot conserves funding up to epoch churn and recorded source credits.

The churn is at most the deposit cap, whose flag must be set from Gloas on.

From PQ, at the last slot of an epoch, the previous epoch's flags each need a bound.

The signers of each flag must hold at most the active balance of the cached state.

From PQ no active, unslashed validator may withdraw in the next epoch.

From PQ the upgrade's merge credits its targets, within the limit its crossing records. -/
theorem funding_slot {x y : ForkedBeaconState preset}
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (indexable : x.state.RegistryIndexable)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (matched : BalancesMatch x.state) (ordered : ExitsOrdered x.state)
    (pending : PendingConsolidationInvariant config x.state)
    (signers : .pq ≤ x.fork → (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot x.state = .ok cached → SignersWithinActive cached)
    (settled : .pq ≤ x.fork → ActiveNotWithdrawable x.state)
    (ok : advanceSlotAcross config checks x = .ok y)
    (events : List (BalanceEvent preset))
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    fundedStake y + fundingCarry y ≤ fundedStake x + fundingCarry x +
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        Apriori.depositCapFor config gloas +
      (events.map fundingCredit).sum := by
  apply funding_slot_of fundedStake
    (fun cachedOk => by obtain ⟨_, eq⟩ := processSlot_ok cachedOk; rw [eq]; rfl)
    funding_slot_increment (fun upgrades replay => funding_slot_upgrades upgrades replay
      (by
        obtain ⟨events, replay', bounded⟩ := upgradeBalanceReplay_bounded upgrades
        rw [replay, Except.ok.injEq] at replay'
        exact replay' ▸ bounded))
    (fun cachedOk boundary _ epochOk middle added replay => ?_) ok events replayed
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  exact funding_epoch gloas
    (fun off => Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le (flag off))
    (by rw [cachedEq]; exact indexable) delay
    ((frame_processSlot cachedOk).balancesMatch matched)
    ((frame_processSlot cachedOk).exitsOrdered ordered)
    (by rw [cachedEq]; exact pending)
    (fun pq => signers pq boundary _ cachedOk)
    (fun pq => by rw [cachedEq]; exact settled pq) epochOk added replay

end EthLib.Consensus.DirectSafety
