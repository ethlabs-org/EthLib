module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.DirectSafety.FundingEpoch

/-!
# Funding across a slot

One slot conserves the funded stake and the deposit carry.

An upgrade can only lower the funded stake.

The exceptions are the credits recorded by its replay and, at an epoch boundary, one epoch of churn.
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

/-- The merge keeps each exit, or sets it to the current epoch. -/
private theorem merge_exits {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      ∃ w, merged.validators.data[i]? = some w ∧
        (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch = getCurrentEpoch pre) := by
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
  let Kept (b : BeaconState preset .hegota) : Prop :=
    ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      ∃ w, b.validators.data[i]? = some w ∧
        (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch = getCurrentEpoch pre)
  have refl : Kept pre := fun _ v found => ⟨v, found, .inl rfl⟩
  have one : Kept first := by
    refine foldlM_ok_invariant_of_mem
      (fun (bt : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) =>
        Kept bt.1) ?_ (b := (pre, [])) refl firstFold
    intro ⟨b, t⟩ registration ⟨b', t'⟩ _ held step
    unfold mergeConsolidationEntry at step
    dsimp only at held step ⊢
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals try exact held
    rename_i sv _ _ _ _ _ inc _ zero set
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    obtain ⟨_, rfl⟩ := setBalance_ok zero
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    intro i v read
    obtain ⟨w, wFound, rel⟩ := held i v read
    by_cases same : registration.validatorIndex.toNat = i
    · subst same
      -- The source exits at the current epoch.
      exact ⟨_, Array.getElem?_eq_getElem (by simpa [BeaconState.putValidator] using inside),
        .inr (by simp [BeaconState.putValidator])⟩
    · exact ⟨w, by simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set,
        same] using wFound, rel⟩
  have two : Kept second := by
    refine foldlM_ok_invariant (fun b => Kept b) ?_ one secondFold
    intro b target b' held step
    unfold setTargetEffectiveBalance at step
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals
      obtain ⟨inside, rfl⟩ := setValidator_ok step
      have tFound := getValidator_eq_ok_iff.mp ‹getValidator b target = .ok _›
      intro i v read
      obtain ⟨w, wFound, rel⟩ := held i v read
      by_cases same : target.toNat = i
      · subst same
        obtain rfl := Option.some.inj (wFound.symm.trans tFound)
        refine ⟨_, Array.getElem?_eq_getElem (by simpa [BeaconState.putValidator] using inside), ?_⟩
        -- The target keeps its exit.
        rcases rel with e1 | e1
        · exact .inl (by simp [BeaconState.putValidator, setMaxEffectiveBalance, e1])
        · exact .inr (by simp [BeaconState.putValidator, setMaxEffectiveBalance, e1])
      · exact ⟨w, by simpa [BeaconState.putValidator, Array.getElem?_set, same] using wFound, rel⟩
  exact two

/-- A successful upgrade of a merged Heze state carries the pending consolidations. -/
private theorem upgradeToPqMerged_consolidations {s : BeaconState preset .hegota}
    {t : BeaconState preset .pq} (ok : upgradeToPqMerged config s = .ok t) :
    (t.pendingConsolidations (by decide)).data = (s.pendingConsolidations (by decide)).data := by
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

/-- The upgrade to PQ raises the funded stake by at most the balance it moves.

The merge moves each source's balance into its target and exits the source at the current epoch.

The other exits only come forward, and the pending consolidations keep their sources.

An effective balance is kept, zeroed, or at most the new balance. -/
private theorem funding_upgradeToPq {s : BeaconState preset .hegota}
    {t : BeaconState preset .pq} (ok : upgradeToPq config s = .ok t) (slot : t.slot = s.slot) :
    fundedStake ⟨.pq, t⟩ ≤ fundedStake ⟨.hegota, s⟩ +
      ∑ i ∈ Finset.range t.balances.data.size,
        (actualBalanceAt ⟨.pq, t⟩ i - actualBalanceAt ⟨.hegota, s⟩ i) := by
  obtain ⟨merged, mid, mergeOk, upgraded, restarted⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok mergeOk
  obtain ⟨computedSize, spec⟩ := computeValidators_spec computed
  have size := upgradeToPq_validators_size ok
  have mergedSize : merged.validators.data.size = s.validators.data.size :=
    computedSize.symm.trans size
  have exits := merge_exits mergeOk
  have mergedEpoch := mergeConsolidationRegistrations_epoch mergeOk
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  -- The queue of the PQ state is the merged queue, which keeps each source.
  have queue : ∀ i, (fundingSources t).any (fun c => c.sourceIndex.toNat == i) =
      (fundingSources s).any (fun c => c.sourceIndex.toNat == i) := by
    obtain ⟨g, retargeted, -⟩ := mergeConsolidationRegistrations_retarget mergeOk
    obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
    have carried := upgradeToPqMerged_consolidations upgraded
    intro i
    simp only [fundingSources, (by decide : Fork.pectra ≤ Fork.pq),
      (by decide : Fork.pectra ≤ Fork.hegota), ↓reduceDIte]
    change ((mid.pendingConsolidations (by decide)).data.toList.any _) = _
    rw [carried, retargeted]
    simp [List.any_map, Function.comp_def]
  rw [← fundingPotential_eq, ← fundingPotential_eq]
  unfold fundingPotential
  rw [size]
  -- Positions past the balances of `t` gain nothing.
  have restrict : ∑ i ∈ Finset.range s.validators.data.size,
      (actualBalanceAt ⟨.pq, t⟩ i - actualBalanceAt ⟨.hegota, s⟩ i) ≤
      ∑ i ∈ Finset.range t.balances.data.size,
        (actualBalanceAt ⟨.pq, t⟩ i - actualBalanceAt ⟨.hegota, s⟩ i) := by
    calc ∑ i ∈ Finset.range s.validators.data.size,
          (actualBalanceAt ⟨.pq, t⟩ i - actualBalanceAt ⟨.hegota, s⟩ i)
        = ∑ i ∈ Finset.range s.validators.data.size ∩ Finset.range t.balances.data.size,
          (actualBalanceAt ⟨.pq, t⟩ i - actualBalanceAt ⟨.hegota, s⟩ i) := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro i inside outside
          have beyond : t.balances.data.size ≤ i := by
            simp only [Finset.mem_inter, Finset.mem_range, not_and, not_lt] at outside
            exact outside (Finset.mem_range.mp inside)
          simp [actualBalanceAt, Array.getElem?_eq_none beyond]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; omega)
  refine le_trans ?_ (Nat.add_le_add_left restrict _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i member
  have inside := Finset.mem_range.mp member
  have mergedIn : i < merged.validators.data.size := by rw [mergedSize]; exact inside
  have outside : i < t.validators.data.size := by rw [size]; exact inside
  -- The merge keeps the exit or sets it to the current epoch; the upgrade only brings it forward.
  have mergedExit : merged.validators.data[i].exitEpoch = s.validators.data[i].exitEpoch ∨
      merged.validators.data[i].exitEpoch = getCurrentEpoch s := by
    obtain ⟨w, wFound, rel⟩ := exits i s.validators.data[i] (by simp [inside])
    obtain rfl := Option.some.inj ((Array.getElem?_eq_getElem mergedIn).symm.trans wFound)
    exact rel
  have exitLe : t.validators.data[i].exitEpoch ≤ merged.validators.data[i].exitEpoch := by
    rw [upgradePqValidator_eq (spec i mergedIn (computedSize ▸ mergedIn))]
    split
    · exact UInt64.le_refl _
    · exact Std.min_le_left
  have effective := upgradeToPq_effectiveBalance_cases ok i
  have found : s.validators.data[i]? = some s.validators.data[i] := by simp [inside]
  have read : t.validators.data[i]? = some t.validators.data[i] := by simp [outside]
  have effT : effectiveAt ⟨.pq, t⟩ i = t.validators.data[i].effectiveBalance.toNat := by
    simp [effectiveAt, read]
  have effS : effectiveAt ⟨.hegota, s⟩ i = s.validators.data[i].effectiveBalance.toNat := by
    simp [effectiveAt, found]
  have balT : actualBalanceAt ⟨.pq, t⟩ i = ((t.balances.data[i]?).map (·.toNat)).getD 0 := rfl
  simp only [read, found, Option.map_some, Option.getD_some] at effective
  rw [← effT, ← effS, ← balT] at effective
  simp only [found, read, Option.map_some, Option.getD_some, funding_counted_eq, epoch, queue]
  split
  · rename_i counted
    have prior : (decide (getCurrentEpoch s < s.validators.data[i].exitEpoch) ||
        (fundingSources s).any (fun c => c.sourceIndex.toNat == i)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at counted ⊢
      rcases counted with unexited | queued
      · have later := UInt64.lt_of_lt_of_le unexited exitLe
        rcases mergedExit with same | now
        · exact .inl (same ▸ later)
        · exact absurd (now ▸ later) (UInt64.lt_irrefl _)
      · exact .inr queued
    simp only [prior, ↓reduceIte]
    have left := le_max_left (effectiveAt ⟨.hegota, s⟩ i) (actualBalanceAt ⟨.hegota, s⟩ i)
    have right := le_max_right (effectiveAt ⟨.hegota, s⟩ i) (actualBalanceAt ⟨.hegota, s⟩ i)
    apply max_le <;> omega
  · exact Nat.zero_le _

/-- An upgrade other than the one to PQ does not raise the funded stake.

The upgrade to Electra can only lower it.

The other upgrades keep the registry, the balances and the slot.

From Fulu on they also keep the queue of consolidations. -/
private theorem funding_slot_upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) (other : s.fork ≠ .hegota) :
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
  · exact absurd rfl other

/-- The upgrades of a slot raise the funded stake by at most the credits of their crossings.

Only the merge at the upgrade to PQ credits anything. -/
private theorem funding_slot_upgrades {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) {crossings : List (BalanceEvent preset)}
    (replayed : upgradeBalanceReplay (config := config) (checks := checks) s = .ok crossings)
    (bounded : EventsBounded crossings) :
    fundedStake t ≤ fundedStake s + (crossings.map fundingCredit).sum := by
  fun_induction processUpgrades config checks s generalizing t crossings with
  | case1 s due ih =>
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp ok
    obtain ⟨rest, restReplay, restBounded⟩ := upgradeBalanceReplay_bounded restOk
    have tail := ih next restOk restReplay restBounded
    rw [upgradeBalanceReplay] at replayed
    simp only [due, ↓reduceIte, nextOk, bind, Except.bind, restReplay] at replayed
    by_cases merge : s.fork = .hegota
    · -- The merge leads the replay with its crossing.
      have notDencun : s.fork ≠ .dencun := by rw [merge]; decide
      rw [ite_eq_right_of_eq_false _ _ (eq_false notDencun),
        ite_eq_left_of_eq_true _ _ (eq_true merge)] at replayed
      simp only [pure, Except.pure, Except.ok.injEq] at replayed
      subst replayed
      obtain ⟨fork, state⟩ := s
      dsimp only at merge
      subst fork
      have slot := (upgradeFrame_upgradeNext nextOk).slot
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨after, upgraded, rfl⟩ := nextOk
      dsimp only at tail slot
      have merged : fundedStake ⟨.pq, after⟩ ≤ fundedStake ⟨.hegota, state⟩ +
          BalanceEvent.credits (⟨.crossing, ⟨.hegota, state⟩, ⟨.pq, after⟩,
            mergeLimit ⟨.hegota, state⟩, mergeLimit ⟨.hegota, state⟩⟩ : BalanceEvent preset) :=
        funding_upgradeToPq upgraded slot
      have head : BalanceEvent.credits (⟨.crossing, ⟨.hegota, state⟩, ⟨.pq, after⟩,
          mergeLimit ⟨.hegota, state⟩, mergeLimit ⟨.hegota, state⟩⟩ : BalanceEvent preset) ≤
          mergeLimit ⟨.hegota, state⟩ :=
        (bounded _ List.mem_cons_self).1
      have credit : fundingCredit (⟨.crossing, ⟨.hegota, state⟩, ⟨.pq, after⟩,
          mergeLimit ⟨.hegota, state⟩, mergeLimit ⟨.hegota, state⟩⟩ : BalanceEvent preset) =
          mergeLimit ⟨.hegota, state⟩ := rfl
      simp only [List.map_cons, List.sum_cons]
      omega
    · have funded := funding_slot_upgrade nextOk merge
      -- Any other crossing only adds a credit.
      have restLe : (rest.map fundingCredit).sum ≤ (crossings.map fundingCredit).sum := by
        by_cases crossing : s.fork = .dencun
        · rw [ite_eq_left_of_eq_true _ _ (eq_true crossing)] at replayed
          split at replayed <;>
            simp only [pure, Except.pure, Except.ok.injEq] at replayed <;> subst replayed <;> simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false crossing),
            ite_eq_right_of_eq_false _ _ (eq_false merge)] at replayed
          simp only [pure, Except.pure, Except.ok.injEq] at replayed
          subst replayed
          exact Nat.le_refl _
      omega
  | case2 s due =>
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    omega

/-- Bounds for caching, epochs and upgrades give the funding bound of a slot. -/
theorem funding_slot_of {x y : ForkedBeaconState preset}
    (potential : ForkedBeaconState preset → Nat) {cap : Nat}
    (cachedBound : ∀ {cached}, processSlot x.state = .ok cached →
      potential ⟨x.fork, cached⟩ = potential x)
    (incrementBound : ∀ (s : BeaconState preset x.fork) next,
      s.slot.toNat ≤ next.toNat →
      potential ⟨x.fork, { s with slot := next }⟩ ≤ potential ⟨x.fork, s⟩)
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
  · rw [same, cachedFund, cachedCarry] at finalBound
    -- Without an epoch pass the events are the crossings.
    simp only [Step.balanceEvents, run.cachedOk, nextOk, notLast, ↓reduceIte, advanceOk,
      crossingOk, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      List.nil_append] at replayed
    subst events
    omega

/-- One slot conserves funding up to epoch churn and recorded source credits.

The churn is at most the deposit cap, whose flag must be set from Gloas on. -/
theorem funding_slot {x y : ForkedBeaconState preset}
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (indexable : x.state.RegistryIndexable)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (matched : BalancesMatch x.state) (ordered : ExitsOrdered x.state)
    (pending : PendingConsolidationInvariant config x.state)
    (ok : advanceSlotAcross config checks x = .ok y)
    (events : List (BalanceEvent preset))
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    fundedStake y + fundingCarry y ≤ fundedStake x + fundingCarry x +
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        Apriori.depositCapFor config gloas +
      (events.map fundingCredit).sum := by
  apply funding_slot_of fundedStake
    (fun cachedOk => by obtain ⟨_, eq⟩ := processSlot_ok cachedOk; rw [eq]; rfl)
    funding_slot_increment (fun upgrades crossed => by
      obtain ⟨events, replay, bounded⟩ := upgradeBalanceReplay_bounded upgrades
      rw [crossed] at replay
      cases replay
      exact funding_slot_upgrades upgrades crossed bounded)
    (fun cachedOk boundary _ epochOk middle added replay => ?_) ok events replayed
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  exact funding_epoch gloas
    (fun off => Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le (flag off))
    (by rw [cachedEq]; exact indexable) delay
    ((frame_processSlot cachedOk).balancesMatch matched)
    ((frame_processSlot cachedOk).exitsOrdered ordered)
    (by rw [cachedEq]; exact pending) epochOk added replay

end EthLib.Consensus.DirectSafety
