module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.DirectSafety.FundingEpoch
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts

/-!
# Funding across a slot

One slot conserves the funded stake and the deposit carry.

An upgrade can lower the funded stake, and the upgrade to PQ moves no balance.

The exceptions are the credits recorded by the replay, whose PQ crossing has limit 0.

At an epoch boundary one epoch of churn is also an exception.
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
  obtain ⟨v, _, _, _, _, found, _, _, setValidator, rfl⟩ := queuePreActivation_steps ok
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
  rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
  · exact Nat.le_refl _
  · obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps queueOk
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

/-- An upgrade that ends before Izar does not raise the funded stake.

Every such upgrade after the one to Electra keeps the registry, the balances and the slot.

From Fulu on it also keeps the queue of consolidations. -/
private theorem funding_slot_upgrade_le {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) (early : t.val.fork < .izar) :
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
  · obtain ⟨_, -, rfl⟩ := ok
    exact absurd early (by dsimp only; decide)

/-- The upgrades of a slot raise the funded stake by at most the credits of their replay.

They must not cross into Izar, whose upgrade can raise it by rounding. -/
private theorem funding_slot_upgrades {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (within : PqUncrossed s.fork t.fork)
    {crossings : List (BalanceEvent preset)} :
    fundedStake t ≤ fundedStake s + (crossings.map fundingCredit).sum := by
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rcases within with early | late
  · fun_induction processUpgrades config checks s generalizing t with
    | case1 s due ih =>
      obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
      refine (ih next rest early).trans (funding_slot_upgrade_le nextOk (Nat.lt_of_not_le ?_))
      -- An upgrade that reaches `.izar` reaches `.pq`, and the fork never falls after it.
      exact fun crossed => absurd early (Nat.not_lt_of_le
        ((upgradeNext_pq_of_izar_le nextOk crossed).trans (processUpgrades_fork_le rest)))
    | case2 => cases ok; exact Nat.le_refl _
  · rw [processUpgrades_eq_of_pq late ok]

/-- Bounds for caching, epochs and upgrades give the funding bound of a slot. -/
theorem funding_slot_of {x y : ForkedBeaconState preset}
    -- The potential, any measure of a state, and a cap on what one epoch adds to it.
    (potential : ForkedBeaconState preset → Nat) {cap : Nat}
    -- The caching of the slot keeps the potential.
    (cachedBound : ∀ {cached}, processSlot x.state = .ok cached →
      potential ⟨x.fork, cached⟩ = potential x)
    -- Moving the slot of a state forward does not raise the potential.
    (incrementBound : ∀ (s : BeaconState preset x.fork) next,
      s.slot.toNat ≤ next.toNat →
      potential ⟨x.fork, { s with slot := next }⟩ ≤ potential ⟨x.fork, s⟩)
    -- The upgrades raise the potential by at most the credits of their crossings.
    (upgradeBound : ∀ {advanced crossings},
      processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y →
      upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩ =
        .ok crossings →
      potential y ≤ potential ⟨x.fork, advanced⟩ + (crossings.map fundingCredit).sum)
    -- At a boundary, the epoch raises the potential plus the carry by at most `cap` and credits.
    (epochBound : ∀ {cached epoched}, processSlot x.state = .ok cached →
      (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (getCurrentEpoch y.state).toNat = (getCurrentEpoch cached).toNat + 1 →
      processEpoch config checks cached = .ok epoched →
      ∀ middle added,
        epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, added) →
        potential ⟨x.fork, epoched⟩ + fundingCarry ⟨x.fork, epoched⟩ ≤
          potential ⟨x.fork, cached⟩ + fundingCarry ⟨x.fork, cached⟩ +
            cap + (added.map fundingCredit).sum)
    -- The slot, with the upgrades due at the slot it reaches, takes `x` to `y`.
    (ok : advanceSlotAcross config checks x = .ok y)
    -- The balance events that the replay of the slot records.
    (events : List (BalanceEvent preset))
    -- The replay of the slot records those events.
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    -- The potential plus the deposit carry at `y`.
    potential y + fundingCarry y ≤
      -- The bound is the same sum at `x`.
      potential x + fundingCarry x +
      -- It adds `cap` times the number of epochs from `x` to `y`.
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * cap +
      -- It also adds the funding credits of the events.
      (events.map fundingCredit).sum := by
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨crossings, crossingOk, _⟩ := upgradeBalanceReplay_bounded upgrades
  have fundedUpgrade := upgradeBound upgrades crossingOk
  have carryUpgrade := depositCarry_processUpgrades upgrades
  change fundingCarry y ≤ fundingCarry ⟨x.fork, advanced⟩ at carryUpgrade
  refine (Nat.add_le_add_left carryUpgrade _).trans ?_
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
    obtain ⟨_, epochOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases epochOk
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
  obtain ⟨last, epochOk⟩ | ⟨notLast, same⟩ := processEpochIfLastSlot_cases epochOk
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

The slot must not cross into Izar: that upgrade can raise the funded stake by rounding.

Take a source of 40.9 ETH that sends 1 ETH, and keeps effective balance 40 ETH.

Its target reaches 2048 ETH, and the two count 0.1 ETH more than before. -/
theorem funding_slot {x y : ForkedBeaconState preset}
    -- The flag that picks the deposit cap.
    (gloas : Bool)
    -- The flag must be set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam)
    -- The slot ends before Izar, or starts from it.
    (within : PqUncrossed x.fork y.fork)
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : x.state.RegistryIndexable)
    -- The withdrawability delay is at least 2 epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The state `x` has one balance for each validator.
    (matched : BalancesMatch x.state)
    -- Each validator may withdraw no earlier than it exits.
    (ordered : ExitsOrdered x.state)
    -- From Electra, pending sources are distinct, activated, with a set exit and withdrawal delay.
    (pending : PendingConsolidationInvariant config x.state)
    -- The slot, with the upgrades due at the slot it reaches, takes `x` to `y`.
    (ok : advanceSlotAcross config checks x = .ok y)
    -- The balance events that the replay of the slot records.
    (events : List (BalanceEvent preset))
    -- The replay of the slot records those events.
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    -- The funded stake plus the deposit carry at `y`.
    fundedStake y + fundingCarry y ≤
      -- The bound is the same sum at `x`.
      fundedStake x + fundingCarry x +
      -- It adds the deposit cap, which bounds the churn, once for each epoch from `x` to `y`.
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        Apriori.depositCapFor config gloas +
      -- It also adds the funding credits of the events.
      (events.map fundingCredit).sum := by
  apply funding_slot_of fundedStake
    (fun cachedOk => by obtain ⟨_, eq⟩ := processSlot_ok cachedOk; rw [eq]; rfl)
    funding_slot_increment (fun upgrades _ => funding_slot_upgrades upgrades within)
    (fun cachedOk boundary _ epochOk middle added replay => ?_) ok events replayed
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  exact funding_epoch gloas
    (fun off => Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le (flag off))
    (by rw [cachedEq]; exact indexable) delay
    ((frame_processSlot cachedOk).balancesMatch matched)
    ((frame_processSlot cachedOk).exitsOrdered ordered)
    (by rw [cachedEq]; exact pending) epochOk added replay

end EthLib.Consensus.DirectSafety
