module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep
public import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
public import EthLib.Consensus.Proofs.UpgradeAttestingSets
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: the upgrade to PQ succeeds on a run

`upgradeToPq_exists_ok_of_run` leaves four obligations of the upgrade (`PqUpgradeObligations`).

This file proves three of them from facts that a run already has.

- Each nonzero pending payment of the merged state names a builder.
  The merge keeps the payments and the builders.
  A payment is part of what its builder owes, and the builder debt invariant
  (`BuilderDebtCovered`) bounds that by the builder's balance.
  A builder with a positive balance is in the registry.
- The payment quorum of the merged state is computed.
  The merge keeps the effective balances within the budget of the run.
- The restart of the departure queues succeeds.
  The upgrade fills the attesting set of its epoch, so the total active balance is computed.

The fourth is the draw of the proposers on the upgraded registry.

Its size and cap follow from the run.

Whether the draws end is a premise, as at every other upgrade.

It also needs a candidate: a validator registered on the merged state, unslashed and active.

Without one the upgrade fails (`upgradeToPqMerged_registered_candidate`).

PQ fork.md at spec 488ade24c says so: "The upgrade needs at least one registered validator".

Registration is voluntary, so no run fact gives that validator.

So `PqUpgradeDrawsEnd` is a named premise.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The premise that stays open -/

/-- The draws of the upgrade to PQ, on the merged state.

For each epoch that the upgrade draws proposers for, a validator registered on the merged state,
unslashed, is active as the upgrade leaves it (`PqUpgradeReady`).

Given one, and the size and cap of the upgraded registry, the draws of that epoch end.

The upgrade draws on the merged state, so the witness is read there.

A validator whose only registration is a consolidation entry counts in `pqRegisteredIndices pre`.

The merge drops that entry, so the upgrade exits it. -/
def PqUpgradeDrawsEnd (pre : BeaconState preset .hegota) : Prop :=
  ∀ m, mergeConsolidationRegistrations pre = .ok m →
    PqUpgradeReady m ∧
    ∀ delay out, computeValidators delay m = .ok out →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        -- A registered, unslashed validator is active in the epoch, as the upgrade leaves it.
        (∃ (i : Nat) (v : Validator), m.validators.data[i]? = some v ∧
          (pqRegisteredIndices m).contains i = true ∧ v.slashed = false ∧
          isActiveValidator (computeRegisteredValidator m v)
            (getCurrentEpoch m + offset.toUInt64) = true) →
        -- No effective balance is above the cap of the draw.
        --
        -- The registry holds at most `2^40` validators.
        (∀ validator ∈ out, validator.effectiveBalance.toNat ≤ drawCap preset .pq) →
        out.size ≤ 2 ^ 40 →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          (post.validatorPqRegistrations (by decide)).data =
            (m.validatorPqRegistrations (by decide)).data →
          ProposersDrawEnd post (getCurrentEpoch m + offset.toUInt64)

/-- The facts of the preset that the upgrade to PQ reads on a run.

- The payment quorum is at least one Gwei, so the builder debt invariant holds along the run.
- The largest stored effective balance, in increments, fits a `Uint16`.
- A full core and a full orbit fit their lists.

Each is proved for mainnet and minimal. -/
structure PqUpgradePreset (preset : Preset) (config : Config) : Prop where
  quorum : preset.PaymentQuorumPositive
  stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16
  fits : AttestingSetFits preset config

/-- The mainnet preset and configuration meet the facts of the upgrade to PQ. -/
theorem PqUpgradePreset.mainnet : PqUpgradePreset Preset.mainnet Config.mainnet :=
  ⟨paymentQuorumPositive_presets.1, storedPq_mainnet, attestingSetFits_mainnet⟩

/-- The minimal preset and configuration meet the facts of the upgrade to PQ. -/
theorem PqUpgradePreset.minimal : PqUpgradePreset Preset.minimal Config.minimal :=
  ⟨paymentQuorumPositive_presets.2, storedPq_minimal, attestingSetFits_minimal⟩

/-- The index of each registration that the upgrade reads is a registered index. -/
theorem pqRegisteredIndices_contains {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration}
    (member : r ∈ upgradeValidatorRegistrations pre) :
    (pqRegisteredIndices pre).contains r.validatorIndex.toNat = true := by
  -- A fold of insertions holds its start and the key of each item.
  have grows : ∀ (items : List ValidatorPQRegistration) (start : Std.TreeSet Nat),
      (r.validatorIndex.toNat ∈ start ∨ r ∈ items) →
        r.validatorIndex.toNat ∈
          items.foldl (fun (keys : Std.TreeSet Nat) x => keys.insert x.validatorIndex.toNat)
            start := by
    intro items
    induction items with
    | nil =>
      intro start held
      simpa using held
    | cons x rest ih =>
      intro start held
      apply ih
      rcases held with old | listed
      · exact .inl (Std.TreeSet.mem_insert.mpr (.inr old))
      · rcases List.mem_cons.mp listed with rfl | later
        · exact .inl Std.TreeSet.mem_insert_self
        · exact .inr later
  unfold pqRegisteredIndices
  rw [← Array.foldl_toList]
  exact Std.TreeSet.contains_iff_mem.mpr (grows _ ∅ (.inr (Array.mem_toList_iff.mpr member)))

/-- A sufficient condition on the Heze state for the witness of `PqUpgradeDrawsEnd`.

For each epoch that the upgrade draws for, some validator is active and unslashed.

It holds a key entry that the upgrade reads, and no consolidation entry names it.

The merge keeps its key entry, its activation, its slashing and its exit. -/
theorem PqUpgradeReady.of_keyOnly {pre m : BeaconState preset .hegota}
    (merge : mergeConsolidationRegistrations pre = .ok m)
    (witness : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, ∃ (i : Nat) (v : Validator),
      pre.validators.data[i]? = some v ∧
      (∃ r ∈ upgradeValidatorRegistrations pre,
        r.validatorIndex.toNat = i ∧ isPqConsolidation r.pqData = false) ∧
      (∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        r.validatorIndex.toNat = i → isPqConsolidation r.pqData = false) ∧
      v.slashed = false ∧ isActiveValidator v (getCurrentEpoch pre + offset.toUInt64) = true) :
    PqUpgradeReady m := by
  intro offset within
  obtain ⟨i, v, found, ⟨r, member, named, key⟩, keyOnly, unslashed, active⟩ :=
    witness offset within
  obtain ⟨w, wFound, keep⟩ := (mergeConsolidationRegistrations_positions merge).2.2 i v found
  obtain ⟨w', wFound', exit⟩ :=
    mergeConsolidationRegistrations_exit_of_keyOnly merge keyOnly v found
  obtain rfl := Option.some.inj (wFound.symm.trans wFound')
  refine ⟨i, w, wFound, ?_, keep.2.1.trans unslashed, ?_⟩
  · -- The merge keeps the key entry.
    have kept : r ∈ upgradeValidatorRegistrations m := by
      rw [upgradeValidatorRegistrations_merge merge]
      exact Array.mem_filter.mpr ⟨member, by simp [key]⟩
    exact named ▸ pqRegisteredIndices_contains kept
  · rw [mergeConsolidationRegistrations_epoch merge]
    simp only [computeRegisteredValidator, isActiveValidator, keep.2.2.1, exit] at active ⊢
    exact active

/-! ## Without a registered candidate the upgrade fails -/

/-- A successful upgrade of a merged state draws a proposer of its epoch.

That proposer is a registered, unslashed validator of the merged state, active at the epoch.

A validator that is not registered exits at the upgrade epoch, so it is not active then.

So with no registered, unslashed, active validator the upgrade fails: the draw has no candidate
and `computeBalanceWeightedSelection` throws `noCandidates`. -/
theorem upgradeToPqMerged_registered_candidate {m : BeaconState preset .hegota}
    {mid : BeaconState preset .pq} (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (ok : upgradeToPqMerged config m = .ok mid) :
    ∃ (i : Nat) (v : Validator), m.validators.data[i]? = some v ∧
      (pqRegisteredIndices m).contains i = true ∧ v.slashed = false ∧
      isActiveValidator (computeRegisteredValidator m v) (getCurrentEpoch m) = true := by
  obtain ⟨-, -, computed, -, -, -, slot, -, -, -, -, -, drawn⟩ := upgradeToPqMerged_steps ok
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.toNat_inj.not.mpr slots
    simp only [UInt64.toNat_zero] at this
    omega
  -- The first entry of the lookahead is a proposer of the upgrade epoch.
  obtain ⟨epoch, proposers, epochIs, proposersOk, member⟩ := initializeProposerLookahead_drawn drawn 0
    (Nat.mul_pos (Nat.succ_pos _) positive)
  have sameEpoch : epoch = getCurrentEpoch m := by
    apply UInt64.toNat_inj.mp
    rw [epochIs, Nat.zero_div, Nat.add_zero]
    simp only [getCurrentEpoch, slot]
  subst sameEpoch
  obtain ⟨w, found, active⟩ := getBeaconProposerIndices_active proposersOk _ member
  have unslashed := (getBeaconProposerIndices_spec (by decide) proposersOk _ member).2 w found
  have drawnOne : ∃ (i : Nat) (w : Validator), mid.validators.data[i]? = some w ∧
      isActiveValidator w (getCurrentEpoch m) = true ∧ w.slashed = false :=
    ⟨_, w, found, active, unslashed⟩
  clear found active unslashed member
  obtain ⟨i, w, found, active, unslashed⟩ := drawnOne
  -- The proposer's validator on the upgraded registry comes from one of the merged state.
  obtain ⟨size, each⟩ := computeValidators_spec computed
  obtain ⟨ho, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have hi : i < m.validators.data.size := size ▸ ho
  obtain ⟨u, role, keys⟩ := each i hi ho
  have same := keys.trans (congrArg _ (upgradePqValidator_eq role))
  refine ⟨i, m.validators.data[i], Array.getElem?_eq_getElem hi, ?_⟩
  cases registered : (pqRegisteredIndices m).contains i
  · -- An unregistered validator exits at the upgrade epoch at the latest.
    rw [registered] at same
    simp only [Bool.false_eq_true, ↓reduceIte] at same
    rw [same] at active
    simp only [isActiveValidator, upgradePqKeys_activationEpoch, upgradePqKeys_exitEpoch,
      Bool.and_eq_true, decide_eq_true_eq] at active
    have before := active.2
    rw [UInt64.min_def] at before
    split at before
    · rename_i early
      have := UInt64.le_iff_toNat_le.mp early
      have := UInt64.lt_iff_toNat_lt.mp before
      omega
    · exact absurd (UInt64.lt_iff_toNat_lt.mp before) (Nat.lt_irrefl _)
  · rw [registered] at same
    simp only [↓reduceIte] at same
    rw [same, upgradePqKeys_slashed] at unslashed
    rw [same] at active
    -- The keys are fields that activity does not read.
    exact ⟨rfl, unslashed, active⟩

/-- The upgrade to PQ fails when, after the merge, no registered, unslashed validator is active at
the upgrade epoch.

The proposer draw of that epoch then has no candidate. -/
theorem upgradeToPq_ne_ok_of_no_candidate {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (none : ∀ m, mergeConsolidationRegistrations pre = .ok m →
      ∀ (i : Nat) (v : Validator), m.validators.data[i]? = some v →
        (pqRegisteredIndices m).contains i = true → v.slashed = false →
        isActiveValidator v (getCurrentEpoch m) = false)
    (post : BeaconState preset .pq) : upgradeToPq config pre ≠ .ok post := by
  intro ok
  obtain ⟨m, mid, merge, upgraded, -⟩ := upgradeToPq_merged ok
  obtain ⟨i, v, found, registered, unslashed, active⟩ :=
    upgradeToPqMerged_registered_candidate slots upgraded
  have inactive := none m merge i v found registered unslashed
  exact Bool.false_ne_true (inactive.symm.trans active)

/-! ## The merged payments name builders -/

/-- On the merged state, each nonzero pending payment names a builder of the registry.

The merge keeps the payments and the builders.

A payment is part of what its builder owes, which the builder's balance covers.

A builder with a positive balance is in the registry. -/
theorem mergedPayments_named {pre m : BeaconState preset .hegota}
    (covered : BuilderDebtCovered pre (by decide))
    (merge : mergeConsolidationRegistrations pre = .ok m) :
    ∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (m.builders (by decide)).data.size := by
  obtain ⟨-, -, builders, payments, -, -⟩ := mergeConsolidationRegistrations_frame merge
  intro payment member nonzero
  rw [builders]
  rw [payments] at member
  -- The payment is part of what its builder owes.
  have part : payment.withdrawal.amount.toNat ≤ owedBy payment.withdrawal.builderIndex
      ((pre.builderPendingPayments (by decide)).elements.toList.map (·.withdrawal)) :=
    amount_le_owedBy (List.mem_map.mpr ⟨payment, by simpa using member, rfl⟩)
  have positive : 0 < payment.withdrawal.amount.toNat := by
    have := UInt64.toNat_inj.not.mpr nonzero
    simp only [UInt64.toNat_zero] at this
    omega
  have owed := covered.covered payment.withdrawal.builderIndex
  unfold pendingBuilderTotal at owed
  exact builderIndex_lt_of_balance_pos (by omega)

/-! ## The merged state keeps the effective balances within the budget -/

variable {start : RunStart} {budget epochs lastEpoch elapsed : Nat}

/-- On a run, the merge keeps the sum of the effective balances within the budget.

With a consolidation entry, each effective balance is within the hysteresis multiple of its
balance (`MergeRatio`), and the merge keeps that and raises no balance sum.

Without one, the merge changes nothing. -/
theorem effectiveBalanceSum_merged_le {pre m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (counted : elapsed ≤ epochs)
    (ratio : MergeRatio (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (merge : mergeConsolidationRegistrations pre = .ok m) :
    effectiveBalanceSum m ≤ budget := by
  have slots : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
    have := conditions.slots
    simp [zero] at this
  by_cases entry : ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      isPqConsolidation r.pqData = true
  · obtain ⟨within, matched⟩ := ratio pre rfl entry
    obtain ⟨mergedWithin, mergedLe⟩ := mergeConsolidationRegistrations_within merge
    have positions := mergeConsolidationRegistrations_positions merge
    have mergedMatched : BalancesMatch m := by
      unfold BalancesMatch at matched ⊢
      rw [positions.1, positions.2.1, matched]
    have bound := (mergedWithin within).effectiveBalanceSum_le mergedMatched
    have supplied := holds.supply
    refine conditions.effective_le_budget counted
      (.inr (bound.trans (Nat.mul_le_mul_right _ ?_)))
    omega
  · -- Without a consolidation entry the merge changes nothing.
    have keys : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        isPqConsolidation r.pqData = false := fun r member => by
      cases flag : isPqConsolidation r.pqData
      · rfl
      · exact absurd ⟨r, member, flag⟩ entry
    have same := (mergeConsolidationRegistrations_eq_self slots keys).symm.trans merge
    cases same
    exact holds.effective_le conditions counted

/-- On a run, the payment quorum of the merged state is computed.

Heze reads no attesting set, so the total active balance needs only the registry within its limit
and the effective balances below `2^64`. With six slots or more the product cannot overflow. -/
theorem mergedQuorum_exists {m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (sizeLe : m.validators.data.size ≤ start.load) (summed : effectiveBalanceSum m ≤ budget) :
    ∃ q, getBuilderPaymentQuorumThreshold m = .ok q := by
  have tripled := conditions.tripled
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok_of_lt (by decide)
    (sizeLe.trans conditions.load.1) (by omega)
  exact ⟨_, getBuilderPaymentQuorumThreshold_of_total totalOk conditions.slots⟩

/-! ## The restart of the departure queues -/

/-- The upgrade of a merged state fills the window of its epoch, before the restart. -/
theorem RingHolds.of_upgradeToPqMerged (three : preset.ATTESTING_SET_EPOCHS = 3)
    {m : BeaconState preset .hegota} {mid : BeaconState preset .pq}
    (ok : upgradeToPqMerged config m = .ok mid) :
    RingHolds mid (getCurrentEpoch mid).toNat := by
  unfold upgradeToPqMerged at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, -, ok⟩ := bind_ok_iff.mp ok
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
  -- The lookahead keeps the slot and every set read.
  obtain ⟨-, slot, hold⟩ := RingHolds.of_upgradeAttestingSets three setsOk (fun _ => rfl)
  refine RingHolds.window_eq ?_ (hold.of_setsKept .of_eq)
  simp only [getCurrentEpoch, slot]

/-- The restart of the departure queues succeeds after the upgrade of a merged state.

The first exit epoch fits in 64 bits.

The exit churn reads the total active balance of the PQ state.

The upgrade wrote the attesting set of its epoch, with members in the registry.

The upgrade keeps the effective balances, so their sum stays below `2^64`. -/
theorem restartDepartureQueues_exists_ok_of_merged {m : BeaconState preset .hegota}
    {mid : BeaconState preset .pq} (three : preset.ATTESTING_SET_EPOCHS = 3)
    (positive : config.DivisorsPositive)
    (within : m.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (summed : effectiveBalanceSum m < 2 ^ 64)
    (room : (getCurrentEpoch m).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (ok : upgradeToPqMerged config m = .ok mid) :
    ∃ post, restartDepartureQueues config mid = .ok post := by
  have slot := (upgradeToPqMerged_builderFields ok).1
  have epoch : getCurrentEpoch mid = getCurrentEpoch m := by
    simp only [getCurrentEpoch, slot]
  have computed := upgradeToPqMerged_validators ok
  obtain ⟨size, -⟩ := computeValidators_spec computed
  -- The upgrade keeps each effective balance, so their sum.
  have reads : ∀ i : Nat, ((mid.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ((m.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 := by
    intro i
    by_cases inside : i < m.validators.data.size
    · have ho : i < mid.validators.data.size := size ▸ inside
      rw [Array.getElem?_eq_getElem ho, Array.getElem?_eq_getElem inside]
      simp only [Option.map_some, Option.getD_some]
      rw [(computeValidators_kept computed i inside ho).2.1]
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt inside),
        Array.getElem?_eq_none (by omega : mid.validators.data.size ≤ i)]
  have sameSum := effectiveBalanceSum_eq_of_reads size reads
  -- The set of the upgrade epoch is held.
  have held : AttestingSetHeld mid (getCurrentEpoch mid) := fun pq =>
    (RingHolds.of_upgradeToPqMerged three ok pq _).mpr ⟨by omega, by omega⟩
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok (state := mid)
    (show mid.validators.data.size ≤ _ by omega) (by omega)
    (upgradeToPqMerged_attestingSetsWellFormed ok).inRange held
  have exitOk : getExitChurnLimit config mid = .ok _ :=
    getExitChurnLimit_ok_iff.mpr ⟨total, totalOk, positive.churnGloas, rfl⟩
  have firstOk : computeActivationExitEpoch preset (getCurrentEpoch mid) =
      .ok ((getCurrentEpoch m).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat).toUInt64 :=
    computeActivationExitEpoch_ok_iff.mpr ⟨by rw [epoch]; exact room, by
      rw [epoch]; exact UInt64.toNat_ofNat_of_lt' room⟩
  -- The churn limit reads neither queue (`churnLimits_queues`).
  have restartedOk : getExitChurnLimit config { mid with
      exitBalanceToConsume := fun _ => 0,
      earliestExitEpoch := fun _ =>
        ((getCurrentEpoch m).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat).toUInt64 } =
      .ok _ := exitOk
  unfold restartDepartureQueues
  simp only [liftAccessor, liftArith, Except.mapError, firstOk, bind, Except.bind, restartedOk,
    pure, Except.pure]
  exact ⟨_, rfl⟩

/-! ## The draws on the upgraded registry -/

/-- On a run, the proposers of the upgrade epoch and its lookahead are drawable on the registry that
the upgrade gives the merged state, under `PqUpgradeDrawsEnd`.

The merge and the upgrade keep the size of the registry, at most `2^40` on a run.

Before the upgrade each effective balance is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.

The merge sets a target's at most `MAX_EFFECTIVE_BALANCE_PQ`, the cap of the PQ draw. -/
theorem mergedDraws {pre m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (draws : PqUpgradeDrawsEnd pre) (merge : mergeConsolidationRegistrations pre = .ok m) :
    ∀ delay out, computeValidators delay m = .ok out →
      ∀ post : BeaconState preset .pq, post.validators.data = out →
        post.randaoMixes.elements = m.randaoMixes.elements →
        (post.validatorPqRegistrations (by decide)).data =
          (m.validatorPqRegistrations (by decide)).data →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64) := by
  intro delay out outOk post validators mixes registrations offset within
  have epoch := mergeConsolidationRegistrations_epoch merge
  obtain ⟨live, drawn⟩ := draws m merge
  obtain ⟨mergedSize, -, mergedCapped⟩ := mergeConsolidationRegistrations_keeps merge
  have size := (computeValidators_spec outOk).1
  have few : out.size ≤ 2 ^ 40 := by
    rw [size, mergedSize]
    exact holds.size_le.trans conditions.load.2.2
  -- Each effective balance of the Heze state is at most the cap of a compounding validator.
  have cap : ∀ v ∈ pre.validators.data,
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
    intro v member
    have bounded := shaped.le_drawCap_of_electra (by decide) (by decide)
      conditions.caps.compounding v member
    have notPq : ¬Fork.pq ≤ Fork.hegota := by decide
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.hegota), ↓reduceIte, drawMax, notPq]
      at bounded
    exact UInt64.le_iff_toNat_le.mpr (bounded.trans (UInt64.le_iff_toNat_le.mp conditions.caps.pq))
  -- The upgrade keeps each effective balance, so the cap of the PQ draw holds.
  have capped : ∀ validator ∈ out, validator.effectiveBalance.toNat ≤ drawCap preset .pq := by
    intro validator member
    obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
    have hi : i < m.validators.data.size := size ▸ ho
    rw [(computeValidators_kept outOk i hi ho).2.1]
    have := UInt64.le_iff_toNat_le.mp (mergedCapped cap _ (Array.getElem_mem hi))
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.pq), ↓reduceIte, drawMax,
      (by decide : Fork.pq ≤ Fork.pq)]
    exact this
  have ends := drawn delay out outOk offset within (live offset within) capped few post
    validators mixes registrations
  rw [epoch] at ends
  exact ⟨validators ▸ few, ends⟩

/-! ## The obligations on a run -/

/-- On a run, the upgrade to PQ meets its obligations at a due Heze state.

The builder debt invariant covers the payments.

`MergeRatio` and the budget cover the quorum and the restart.

The draws are `PqUpgradeDrawsEnd`, the premise that stays open. -/
theorem PqUpgradeObligations.of_run {pre : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (counted : elapsed ≤ epochs) (ended : (getCurrentEpoch pre).toNat ≤ lastEpoch)
    (ratio : MergeRatio (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (covered : BuilderDebtCovered pre (by decide)) (draws : PqUpgradeDrawsEnd pre) :
    PqUpgradeObligations config pre := by
  have budgetLt : budget < 2 ^ 64 := by
    have := conditions.tripled
    omega
  -- The exit ceiling at the last epoch is past the last epoch and the longest lookahead.
  have room : (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
    have first := conditions.firstStart
    have exitRoom := conditions.exitRoom
    have step : 1 ≤ start.exitStep preset budget := Nat.le_add_left _ _
    have grown : start.ceiling + epochs ≤ start.ceilingAt preset budget epochs := by
      unfold RunStart.ceilingAt
      have := Nat.le_mul_of_pos_right epochs step
      omega
    omega
  refine ⟨fun m merge => ?_, fun m mid merge upgraded => ?_⟩
  all_goals
    have summed := effectiveBalanceSum_merged_le conditions holds counted ratio merge
    have sizeLe : m.validators.data.size ≤ start.load :=
      (mergeConsolidationRegistrations_keeps merge).1 ▸ holds.size_le
  · exact ⟨mergedPayments_named covered merge, mergedQuorum_exists conditions sizeLe summed,
      mergedDraws conditions holds shaped draws merge⟩
  · exact restartDepartureQueues_exists_ok_of_merged conditions.ring.2 conditions.configPositive
      (sizeLe.trans conditions.load.1) (by omega)
      (by rw [mergeConsolidationRegistrations_epoch merge]; exact room) upgraded

/-- On a run, the upgrade to PQ succeeds at a due Heze state.

Each fact it reads is a fact of the run, a fact of the preset, or the builder debt invariant.

The draws of the upgrade are the one premise, `PqUpgradeDrawsEnd`: registration is voluntary, and
without a registered candidate the upgrade fails (`upgradeToPq_ne_ok_of_no_candidate`). -/
theorem upgradeToPq_exists_ok_of_run_draws {pre : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (counted : elapsed ≤ epochs) (ended : (getCurrentEpoch pre).toNat ≤ lastEpoch)
    (registered : RegisteredValidatorsEligible pre (by decide))
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (fits : AttestingSetFits preset config)
    (ratio : MergeRatio (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (covered : BuilderDebtCovered pre (by decide)) (draws : PqUpgradeDrawsEnd pre) :
    ∃ post, upgradeToPq config pre = .ok post :=
  upgradeToPq_exists_ok_of_run conditions holds shaped counted ended registered stored fits
    (PqUpgradeObligations.of_run conditions holds shaped counted ended ratio covered draws)

/-! ## The context of a run at a due Heze state -/

/-- The facts that a run has at a Heze state where the upgrade to PQ is due.

Some conditions of a run hold, and the state keeps the bounds of a run within them.

The state keeps its shape, each registered validator is eligible, and `MergeRatio` holds.

They do not name the start of the run, so a run of any start reads the same context. -/
def PqUpgradeContext (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  ∃ (start : RunStart) (budget epochs lastEpoch elapsed : Nat),
    RunConditions preset config start budget epochs lastEpoch ∧
    RunBounded config start budget elapsed pre ∧ elapsed ≤ epochs ∧
    (getCurrentEpoch pre).toNat ≤ lastEpoch ∧ Shaped pre ∧
    RegisteredValidatorsEligible pre (by decide) ∧
    MergeRatio (⟨.hegota, pre⟩ : ForkedBeaconState preset)

/-- In the context of a run, the upgrade to PQ succeeds when its draws end and each builder's
debt is covered. -/
theorem upgradeToPq_exists_ok_of_context {pre : BeaconState preset .hegota}
    (pq : PqUpgradePreset preset config) (context : PqUpgradeContext config pre)
    (covered : BuilderDebtCovered pre (by decide)) (draws : PqUpgradeDrawsEnd pre) :
    ∃ post, upgradeToPq config pre = .ok post := by
  obtain ⟨_, _, _, _, _, conditions, holds, counted, ended, shaped, registered, ratio⟩ := context
  exact upgradeToPq_exists_ok_of_run_draws conditions holds shaped counted ended registered
    pq.stored pq.fits ratio covered draws

end EthLib.Consensus
