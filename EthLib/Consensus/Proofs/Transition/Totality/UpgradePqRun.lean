module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
public import EthLib.Consensus.Proofs.Transition.OrbitSizes
public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep
public import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
public import EthLib.Consensus.Proofs.UpgradeAttestingSets
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: the upgrade to PQ succeeds on a run

`upgradeToPq_exists_ok_of_run` leaves three obligations of the upgrade (`PqUpgradeObligations`).

This file proves two of them from facts that a run already has.

- Each nonzero pending payment of the merged state names a builder.
  The merge keeps the payments and the builders.
  A payment is part of what its builder owes.
  The builder debt invariant (`BuilderDebtCovered`) bounds that by the builder's balance.
  A builder with a positive balance is in the registry.
- The payment quorum of the merged state is computed.
  The merge keeps the effective balances within the budget of the run.

The third is the draw of the proposers on the upgraded registry.

It also draws the payload timeliness committees of the upgrade epoch and the next (196f71028).

It draws them on the state after the proposers.

Their size, cap and sets follow from the run.

Whether the draws end is a premise, as at every other upgrade.

They also need `SLOTS_PER_EPOCH` validators registered on the merged state, in each epoch drawn.

Each is unslashed and active (`PqUpgradeReady`), so that each slot has a member of its committees.

Without any such validator the upgrade fails (`upgradeToPqMerged_registered_candidate`).

Registration is voluntary, so no run fact gives those validators.

So `PqUpgradeDrawsEnd` is a named premise.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The premise that stays open -/

/-- The draws of the upgrade to PQ, on the merged state.

In each epoch that the upgrade draws for, `PqUpgradeReady` holds on the merged state (196f71028).

It asks for `SLOTS_PER_EPOCH` registered, unslashed validators, active as the upgrade leaves them.

Given them, and the size and cap of the upgraded registry, the draws of that epoch end.

The upgrade draws on the merged state, so the witnesses are read there.

A validator whose only registration is a consolidation entry counts in `pqRegisteredIndices pre`.

The merge drops that entry, so the upgrade exits it.

The merge reads the state without its unfinalized registrations. -/
def PqUpgradeDrawsEnd (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  ∀ m, mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok m →
    PqUpgradeReady m ∧
    (∀ delay out, computeValidators delay m
        (registrationThresholds (removeUnfinalizedPqRegistrations pre)) = .ok out →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        -- `SLOTS_PER_EPOCH` registered, unslashed validators are active in the epoch.
        PqUpgradeLiveAt m (getCurrentEpoch m + offset.toUInt64) →
        -- No effective balance is above the cap of the draw.
        --
        -- The registry holds at most `2^40` validators.
        (∀ validator ∈ out, validator.effectiveBalance.toNat ≤ drawCap preset .pq) →
        out.size ≤ 2 ^ 40 →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          ProposersDrawEnd post (getCurrentEpoch m + offset.toUInt64)) ∧
    -- The payload timeliness committees of the epoch are drawn on the state after the proposers.
    --
    -- They end once their slot has a member, which `PqUpgradeReady` gives.
    ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      ∀ post, upgradeToPqMergedLookahead config
          (registrationThresholds (removeUnfinalizedPqRegistrations pre)) m = .ok post →
        (∀ validator ∈ post.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset .pq) →
        post.validators.data.size ≤ 2 ^ 40 →
        PtcDrawsEndOfMembers post (getCurrentEpoch m + offset.toUInt64)

/-- The facts of the preset that the upgrade to PQ reads on a run.

- The payment quorum is at least one Gwei, so the builder debt invariant holds along the run.
- The largest stored effective balance, in increments, fits a `Uint16`.
- A full core and a full orbit fit their lists.
- An orbit has at least `SLOTS_PER_EPOCH` seats, so the upgrade's sets fill every slot.

Each is proved for mainnet and minimal. -/
structure PqUpgradePreset (preset : Preset) (config : Config) : Prop where
  quorum : preset.PaymentQuorumPositive
  stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16
  /-- The threshold pass adds an increment to a cap of at most `2^16` increments. -/
  room : 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64
  fits : AttestingSetFits preset config
  orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat

/-- The mainnet preset and configuration meet the facts of the upgrade to PQ. -/
theorem PqUpgradePreset.mainnet : PqUpgradePreset Preset.mainnet Config.mainnet :=
  ⟨paymentQuorumPositive_presets.1, storedPq_mainnet, incrementRoom_mainnet,
    attestingSetFits_mainnet, by decide⟩

/-- The minimal preset and configuration meet the facts of the upgrade to PQ. -/
theorem PqUpgradePreset.minimal : PqUpgradePreset Preset.minimal Config.minimal :=
  ⟨paymentQuorumPositive_presets.2, storedPq_minimal, incrementRoom_minimal,
    attestingSetFits_minimal, by decide⟩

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

/-- A sufficient condition on the Heze state for the witnesses of `PqUpgradeDrawsEnd`.

For each epoch that the upgrade draws for, `SLOTS_PER_EPOCH` distinct validators survive.

Each is active and unslashed at that epoch, with an eligible self-registration.

None has a consolidation entry, so no transfer moves it.

That is a sufficient way to establish the right side of `MassConsolidation.attestingCandidates_iff`.

It also excludes every consolidation entry of the owner, even one the merge does not apply.

That theorem equates it with non-empty `get_attesting_candidates` at that epoch (spec 50179bbb9).

The merge keeps each one's registration, its activation, its slashing and its exit. -/
theorem PqUpgradeReady.of_keyOnly {pre m : BeaconState preset .hegota}
    (merge : mergeConsolidationRegistrations pre = .ok m)
    (witness : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, ∃ indices : List Nat,
      indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
      ∀ i ∈ indices, ∃ v : Validator, pre.validators.data[i]? = some v ∧
        (∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = i) ∧
        (∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
          r.validatorIndex.toNat = i → isConsolidationEntry r = false) ∧
        v.slashed = false ∧ isActiveValidator v (getCurrentEpoch pre + offset.toUInt64) = true) :
    PqUpgradeReady m := by
  intro offset within
  obtain ⟨indices, distinct, enough, each⟩ := witness offset within
  refine ⟨indices, distinct, enough, fun i listed => ?_⟩
  obtain ⟨v, found, ⟨r, member, named⟩, keyOnly, unslashed, active⟩ := each i listed
  obtain ⟨w, wFound, keep⟩ := (mergeConsolidationRegistrations_positions merge).2.2 i v found
  obtain ⟨w', wFound', exit⟩ :=
    mergeConsolidationRegistrations_exit_of_keyOnly merge keyOnly v found
  obtain rfl := Option.some.inj (wFound.symm.trans wFound')
  refine ⟨w, wFound, ?_, keep.2.1.trans unslashed, ?_⟩
  · -- The merge keeps the registrations.
    have kept : r ∈ upgradeValidatorRegistrations m := by
      rw [upgradeValidatorRegistrations_merge merge]
      exact member
    exact named ▸ pqRegisteredIndices_contains kept
  · rw [mergeConsolidationRegistrations_epoch merge]
    simp only [computeRegisteredValidator, isActiveValidator, keep.2.2.1, exit] at active ⊢
    exact active

/-! ## Without a registered candidate the upgrade fails -/

/-- A successful upgrade of a merged state draws a proposer of its epoch.

That proposer is a registered, unslashed validator of the merged state, active at the epoch.

A validator that is not registered exits at the upgrade epoch, so it is not active then.

So with no registered, unslashed, active validator the upgrade fails:

the draw has no candidate and `computeBalanceWeightedSelection` throws `noCandidates`. -/
theorem upgradeToPqMerged_registered_candidate {sweepThresholds : Std.TreeMap Nat Gwei}
    {m : BeaconState preset .hegota}
    {mid : BeaconState preset .pq} (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (ok : upgradeToPqMerged config sweepThresholds m = .ok mid) :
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
  have same := keys.trans (congrArg (fun x => upgradeSweepThreshold preset sweepThresholds i
    (upgradePqKeys (upgradePqData m i) x)) (upgradePqValidator_eq role))
  refine ⟨i, m.validators.data[i], Array.getElem?_eq_getElem hi, ?_⟩
  cases registered : (pqRegisteredIndices m).contains i
  · -- An unregistered validator exits at the upgrade epoch at the latest.
    rw [registered] at same
    simp only [Bool.false_eq_true, ↓reduceIte] at same
    rw [same] at active
    simp only [isActiveValidator, upgradeSweepThreshold_activationEpoch,
      upgradeSweepThreshold_exitEpoch, upgradePqKeys_activationEpoch, upgradePqKeys_exitEpoch,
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
    rw [same, upgradeSweepThreshold_slashed, upgradePqKeys_slashed] at unslashed
    rw [same] at active
    -- The keys are fields that activity does not read.
    exact ⟨rfl, unslashed, active⟩

/-- The upgrade to PQ fails when:

after the merge, no registered, unslashed validator is active at the upgrade epoch.

The proposer draw of that epoch then has no candidate. -/
theorem upgradeToPq_ne_ok_of_no_candidate {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (none : ∀ m, mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok m →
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

With a consolidation entry, part of `MergeRatio` is a bound on each effective balance.

The bound is the hysteresis multiple of its balance.

The merge keeps that bound and raises no balance sum.

Without one, the merge changes nothing. -/
theorem effectiveBalanceSum_merged_le {pre m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (counted : elapsed ≤ epochs)
    (ratio : MergeRatio (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (merge : mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok m) :
    effectiveBalanceSum m ≤ budget := by
  -- The merge reads the registrations that the filter of the upgrade keeps, a sublist.
  by_cases entry : ∃ r ∈ ((removeUnfinalizedPqRegistrations pre).validatorPqRegistrations
      (by decide)).data, isConsolidationEntry r = true
  · obtain ⟨r, member, flag⟩ := entry
    obtain ⟨within, matched⟩ := ratio pre rfl ⟨r, (Array.mem_filter.mp member).1, flag⟩
    obtain ⟨mergedWithin, mergedLe⟩ := mergeConsolidationRegistrations_within merge
    have positions := mergeConsolidationRegistrations_positions merge
    have mergedMatched : BalancesMatch m := by
      unfold BalancesMatch at matched ⊢
      rw [positions.1, positions.2.1, matched]
    have bound := (mergedWithin within).effectiveBalanceSum_le mergedMatched
    have supplied := holds.supply
    have balanceEq : balanceSum (removeUnfinalizedPqRegistrations pre) = balanceSum pre := rfl
    refine conditions.effective_le_budget counted
      (.inr (bound.trans (Nat.mul_le_mul_right _ ?_)))
    omega
  · -- Without a consolidation entry the pass raises no effective balance.
    have keys : ∀ r ∈ ((removeUnfinalizedPqRegistrations pre).validatorPqRegistrations
        (by decide)).data, isConsolidationEntry r = false := fun r member => by
      cases flag : isConsolidationEntry r
      · rfl
      · exact absurd ⟨r, member, flag⟩ entry
    exact (mergeConsolidationRegistrations_effective_le merge keys).trans
      (holds.effective_le conditions counted)

/-- On a run, the payment quorum of the merged state is computed.

Heze reads no attesting set.

So the total active balance needs only two facts:

the registry within its limit, and the sum of the effective balances below `2^64`.

With six slots or more the product cannot overflow. -/
theorem mergedQuorum_exists {m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (sizeLe : m.validators.data.size ≤ start.load) (summed : effectiveBalanceSum m ≤ budget) :
    ∃ q, getBuilderPaymentQuorumThreshold m = .ok q := by
  have tripled := conditions.tripled
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok_of_lt (by decide)
    (sizeLe.trans conditions.load.1) (by omega)
  exact ⟨_, getBuilderPaymentQuorumThreshold_of_total totalOk conditions.slots⟩

/-! ## The ring window after the upgrade -/

/-- The upgrade of a merged state up to the proposer lookahead fills the window of its epoch.

The epoch after its own fits in 64 bits, since the upgrade writes its set. -/
theorem RingHolds.of_upgradeToPqMergedLookahead {sweepThresholds : Std.TreeMap Nat Gwei}
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    {m : BeaconState preset .hegota} {mid : BeaconState preset .pq}
    (ok : upgradeToPqMergedLookahead config sweepThresholds m = .ok mid) :
    RingHolds mid (getCurrentEpoch mid).toNat ∧ (getCurrentEpoch m).toNat + 1 < 2 ^ 64 := by
  unfold upgradeToPqMergedLookahead at ok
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
  refine ⟨RingHolds.window_eq ?_ (hold.of_setsKept .of_eq), ?_⟩
  · simp only [getCurrentEpoch, slot]
  · simpa [getCurrentEpoch] using upgradeAttestingSets_next setsOk

/-- The upgrade of a merged state fills the window of its epoch, before the restart. -/
theorem RingHolds.of_upgradeToPqMerged {sweepThresholds : Std.TreeMap Nat Gwei}
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    {m : BeaconState preset .hegota} {mid : BeaconState preset .pq}
    (ok : upgradeToPqMerged config sweepThresholds m = .ok mid) :
    RingHolds mid (getCurrentEpoch mid).toNat := by
  -- The redraw writes only the window, which no set read sees.
  replace ok := upgradeToPqMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  exact (RingHolds.of_upgradeToPqMergedLookahead three ok).1.of_setsKept .of_eq

/-! ## The upgrade's attesting sets have members for every slot -/

/-- An attesting set drawn from distinct candidates has the orbit's size or all of them, at least.

Each candidate is in the core or in the pool of the orbit.

The orbit draws `min ORBIT_SIZE pool` members. -/
theorem computeAttestingSet_members_length {state : BeaconState preset .pq} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {set : AttestingSet preset}
    (ok : computeAttestingSet config state epoch core candidates = .ok set)
    (distinct : candidates.Nodup) :
    set.epoch = epoch ∧ min config.ORBIT_SIZE.toNat candidates.length ≤ set.members.length := by
  have sizes := computeAttestingSet_orbitSizes ok
  simp only [computeAttestingSet, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨orbit, -, coreStored, coreOk, orbitStored, -, count, -, rfl⟩ := ok
  refine ⟨rfl, ?_⟩
  obtain ⟨countEq, orbitSize⟩ := sizes
  simp only at countEq orbitSize
  -- The candidates in the core are distinct members of the core.
  have inCore : (candidates.filter (core.contains ·)).length ≤ core.length :=
    ((distinct.filter _).subperm fun x member => by
      simpa using (List.mem_filter.mp member).2).length_le
  have split := List.length_eq_length_filter_add (core.contains ·) (l := candidates)
  have notCore : (candidates.filter (!core.contains ·)).length =
      (candidates.filter (fun x => !(core.contains x))).length := rfl
  simp only [AttestingSet.members, List.length_mergeSort, List.length_append,
    toAttestingSetIndices_ok coreOk, Array.length_toList, orbitSize, countEq]
  rw [← notCore] at split
  omega

/-- The upgrade's attesting sets of its epoch and the next are read back as drawn.

Each is the set that `computeAttestingSet` draws from the candidates of its epoch.

It reads them on a state with the registry of the upgraded state. -/
theorem getAttestingSet_upgradeAttestingSets {p q : BeaconState preset .pq}
    (three : preset.ATTESTING_SET_EPOCHS = 3) (ok : upgradeAttestingSets config p = .ok q)
    {offset : Nat} (within : offset ≤ 1) :
    ∃ set core candidates, getAttestingSet q (Nat.le_refl _)
        (getCurrentEpoch p + offset.toUInt64) = .ok set ∧
      getAttestingCandidates p (getCurrentEpoch p + offset.toUInt64) = .ok candidates ∧
      computeAttestingSet config q (getCurrentEpoch p + offset.toUInt64) core candidates =
        .ok set := by
  unfold upgradeAttestingSets at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨core, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨next, nextOk, ok⟩ := bind_ok_iff.mp ok
  have nextNat := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  have nextFits := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).1
  simp only [UInt64.toNat_one] at nextNat nextFits
  simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨s, sOk, q', qOk, qEq'⟩ := ok
  obtain rfl := Except.ok.inj qEq'
  -- The writes keep the registry, which the candidates read.
  have middleFrame : middle.validators = p.validators ∧ middle.slot = p.slot := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · obtain ⟨_, -, middleOk⟩ := bind_ok_iff.mp middleOk
      cases middleOk
      exact ⟨rfl, rfl⟩
    · cases middleOk
      exact ⟨rfl, rfl⟩
  have sFrame := writeUpgradeAttestingSetWith_frame sOk
  have qFrame := writeUpgradeAttestingSetWith_frame qOk
  unfold writeUpgradeAttestingSetWith computeUpgradeAttestingSetWith at sOk qOk
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at sOk qOk
  obtain ⟨set1, ⟨cands1, cands1Ok, set1Ok⟩, ring1, ring1Ok, sEq⟩ := sOk
  obtain ⟨set2, ⟨cands2, cands2Ok, set2Ok⟩, ring2, ring2Ok, qEq⟩ := qOk
  have candidatesEq : ∀ e, getAttestingCandidates middle e = getAttestingCandidates p e := by
    intro e
    unfold getAttestingCandidates
    rw [middleFrame.1]
  have candidatesS : ∀ e, getAttestingCandidates s e = getAttestingCandidates p e := by
    intro e
    rw [← candidatesEq, sFrame]
    rfl
  have distinct1 := (getAttestingCandidates_spec cands1Ok).1
  have distinct2 := (getAttestingCandidates_spec cands2Ok).1
  have tag1 := (computeAttestingSet_members_length set1Ok distinct1).1
  have tag2 := (computeAttestingSet_members_length set2Ok distinct2).1
  -- The two epochs fall in different slots of a ring of three.
  have differ : getCurrentEpoch p % preset.ATTESTING_SET_EPOCHS ≠
      next % preset.ATTESTING_SET_EPOCHS := by
    intro same
    have := congrArg UInt64.toNat same
    rw [UInt64.toNat_mod, UInt64.toNat_mod, three, nextNat] at this
    simp only [show (3 : UInt64).toNat = 3 from rfl] at this
    omega
  have computedS : computeAttestingSet config s = computeAttestingSet config q' := by
    rw [← qEq]
    rfl
  -- The epoch of the write is the epoch of `middle`, which keeps the slot.
  have epochMiddle : getCurrentEpoch middle = getCurrentEpoch p := by
    simp only [getCurrentEpoch, middleFrame.2]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp within with rfl | rfl
  · -- The upgrade epoch: the second write leaves its slot.
    have epochEq : getCurrentEpoch p + (0 : Nat).toUInt64 = getCurrentEpoch p := by
      simp
    rw [epochEq]
    refine ⟨set1, core, cands1, ?_, by rw [← candidatesEq]; exact cands1Ok, ?_⟩
    · rw [← qEq]
      unfold getAttestingSet
      dsimp only
      have other : next % preset.ATTESTING_SET_EPOCHS ≠
          getCurrentEpoch p % preset.ATTESTING_SET_EPOCHS := fun same => differ same.symm
      rw [readCircular_writeCircular_of_ne ring2Ok other, ← sEq]
      dsimp only
      rw [readCircular_writeCircular ring1Ok]
      simp [tag1, bind, Except.bind, pure, Except.pure]
    · rw [← computedS, sFrame]
      exact set1Ok
  · -- The next epoch: the second write holds it.
    have epochEq : getCurrentEpoch p + (1 : Nat).toUInt64 = next := by
      apply UInt64.toNat_inj.mp
      rw [Base.Uint64.toNat_add_of_lt (by simpa using nextFits)]
      simpa using nextNat.symm
    rw [epochEq]
    refine ⟨set2, core, cands2, ?_, by rw [← candidatesS]; exact cands2Ok, ?_⟩
    · rw [← qEq]
      unfold getAttestingSet
      dsimp only
      rw [readCircular_writeCircular ring2Ok]
      simp [tag2, bind, Except.bind, pure, Except.pure]
    · rw [← qEq]
      exact set2Ok

/-- A position of an active, unslashed validator is a candidate of the epoch. -/
theorem mem_toNat_getAttestingCandidates {state : BeaconState preset .pq} {epoch : Epoch}
    {candidates : List ValidatorIndex}
    (computed : getAttestingCandidates state epoch = .ok candidates) {i : Nat}
    {validator : Validator} (read : state.validators.data[i]? = some validator)
    (active : isActiveValidator validator epoch = true) (unslashed : validator.slashed = false) :
    i ∈ candidates.map UInt64.toNat := by
  unfold getAttestingCandidates at computed
  obtain ⟨fits, rfl⟩ := Uint64.mapM_ofNatChecked_eq_ok_iff.mp (mapError_ok_iff.mp computed)
  have position : i ∈ (state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if isActiveValidator validator epoch && !validator.slashed then some index else none) :=
    List.mem_filterMap.mpr ⟨(validator, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using read),
      by simp [active, unslashed]⟩
  rw [List.map_map]
  exact List.mem_map.mpr ⟨i, position, by
    simp [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (fits i position)]⟩

/-- The upgrade up to the proposer lookahead holds `SLOTS_PER_EPOCH` attesters in each epoch drawn.

It needs `PqUpgradeLiveAt`, and an orbit of at least `SLOTS_PER_EPOCH` seats.

The live validators are candidates of the upgraded state.

The orbit holds `SLOTS_PER_EPOCH` of them, or every candidate. -/
theorem slots_le_active_of_upgradeToPqMergedLookahead {sweepThresholds : Std.TreeMap Nat Gwei}
    {m : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (three : preset.ATTESTING_SET_EPOCHS = 3)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    (ok : upgradeToPqMergedLookahead config sweepThresholds m = .ok post) {offset : Nat}
    (within : offset ≤ 1)
    (live : PqUpgradeLiveAt m (getCurrentEpoch m + offset.toUInt64)) :
    preset.SLOTS_PER_EPOCH.toNat ≤
      (getActiveValidatorIndices post (getCurrentEpoch m + offset.toUInt64)).length := by
  unfold upgradeToPqMergedLookahead at ok
  obtain ⟨validators, computed, ok⟩ := bind_ok_iff.mp ok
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
  obtain ⟨set, core, candidates, read, listed, drawn⟩ :=
    getAttestingSet_upgradeAttestingSets three setsOk within
  have distinct := (getAttestingCandidates_spec listed).1
  have bound := (computeAttestingSet_members_length drawn distinct).2
  -- Each live validator is a candidate of the upgraded registry.
  obtain ⟨indices, unique, enough, each⟩ := live
  have computedOut : computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY m
    sweepThresholds =
      .ok validators := computed
  have inside : ∀ i ∈ indices, i ∈ candidates.map UInt64.toNat := by
    intro i member
    obtain ⟨v, found, registered, unslashed, active⟩ := each i member
    have upgraded := computeValidators_registered computedOut found registered
    exact mem_toNat_getAttestingCandidates listed (by exact upgraded) (by exact active)
      (by rw [upgradeSweepThreshold_slashed, upgradePqKeys_slashed]; exact unslashed)
  have counted : indices.length ≤ candidates.length := by
    have := (unique.subperm inside).length_le
    simpa using this
  have read' : getAttestingSet sets (Nat.le_refl _) (getCurrentEpoch m + offset.toUInt64) =
      .ok set := read
  unfold getActiveValidatorIndices
  rw [dite_eq_left (show Fork.pq ≤ Fork.pq from Nat.le_refl _)]
  split
  · rename_i got heq
    obtain rfl := Except.ok.inj (heq.symm.trans read')
    omega
  · rename_i heq
    exact absurd (heq.symm.trans read') (by simp)

/-! ## The draws on the upgraded registry -/

/-- On a run, the proposers of the upgrade epoch and its lookahead are drawable.

They are drawable on the registry that the upgrade gives the merged state.

This holds under `PqUpgradeDrawsEnd`.

The merge and the upgrade keep the size of the registry, at most `2^40` on a run.

Before the upgrade each effective balance is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.

The merge sets a target's at most `MAX_EFFECTIVE_BALANCE_PQ`, the cap of the PQ draw. -/
theorem mergedDraws {pre m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (draws : PqUpgradeDrawsEnd config pre)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok m) :
    ∀ delay out, computeValidators delay m
        (registrationThresholds (removeUnfinalizedPqRegistrations pre)) = .ok out →
      ∀ post : BeaconState preset .pq, post.validators.data = out →
        post.randaoMixes.elements = m.randaoMixes.elements →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64) := by
  intro delay out outOk post validators mixes offset within
  have epoch := mergeConsolidationRegistrations_epoch merge
  obtain ⟨live, drawn, -⟩ := draws m merge
  obtain ⟨mergedSize, -, mergedCapped⟩ :=
    mergeConsolidationRegistrations_keeps ⟨conditions.caps.compounding, conditions.caps.pq⟩ merge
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
    validators mixes
  rw [epoch] at ends
  exact ⟨validators ▸ few, ends⟩

/-- On a run, the payload timeliness committees of the upgrade epoch and the next are drawable.

They are drawable on the state after the proposers, under `PqUpgradeDrawsEnd` (spec 196f71028).

That state's attesting sets are well formed and hold the sets of both epochs.

Its registry has the size and cap of the run, as for the proposers. -/
theorem mergedPtcDrawable
    {pre m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (draws : PqUpgradeDrawsEnd config pre)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok m) :
    ∀ post, upgradeToPqMergedLookahead config
        (registrationThresholds (removeUnfinalizedPqRegistrations pre)) m = .ok post →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable post (getCurrentEpoch pre + offset.toUInt64) := by
  intro post ok offset within
  have epoch := mergeConsolidationRegistrations_epoch merge
  obtain ⟨live, -, ends⟩ := draws m merge
  obtain ⟨mergedSize, -, mergedCapped⟩ := mergeConsolidationRegistrations_keeps
    ⟨conditions.caps.compounding, conditions.caps.pq⟩ merge
  obtain ⟨-, -, computed, -, -, -, slot, -⟩ := upgradeToPqMergedLookahead_steps ok
  have size := (computeValidators_spec computed).1
  have sizeLe : post.validators.data.size ≤ start.load := by
    rw [size, mergedSize]
    exact holds.size_le
  have few : post.validators.data.size ≤ 2 ^ 40 := sizeLe.trans conditions.load.2.2
  -- Each effective balance of the Heze state is at most the cap of the PQ draw, as for proposers.
  have cap : ∀ v ∈ pre.validators.data,
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
    intro v member
    have bounded := shaped.le_drawCap_of_electra (by decide) (by decide)
      conditions.caps.compounding v member
    have notPq : ¬Fork.pq ≤ Fork.hegota := by decide
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.hegota), ↓reduceIte, drawMax, notPq]
      at bounded
    exact UInt64.le_iff_toNat_le.mpr (bounded.trans (UInt64.le_iff_toNat_le.mp conditions.caps.pq))
  have capped : ∀ validator ∈ post.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset .pq := by
    intro validator member
    obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
    have hi : i < m.validators.data.size := size ▸ ho
    rw [(computeValidators_kept computed i hi ho).2.1]
    have := UInt64.le_iff_toNat_le.mp (mergedCapped cap _ (Array.getElem_mem hi))
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.pq), ↓reduceIte, drawMax,
      (by decide : Fork.pq ≤ Fork.pq)]
    exact this
  have wellFormed := upgradeToPqMergedLookahead_attestingSetsWellFormed ok
  obtain ⟨ring, nextFits⟩ := RingHolds.of_upgradeToPqMergedLookahead conditions.ring.three ok
  -- The filter of unfinalized registrations keeps the slot, so the epochs are those of `pre`.
  have epochPost : getCurrentEpoch post = getCurrentEpoch pre :=
    (show getCurrentEpoch post = getCurrentEpoch m by simp only [getCurrentEpoch, slot]).trans epoch
  have nextFitsPre : (getCurrentEpoch pre).toNat + 1 < 2 ^ 64 := by
    rw [epoch] at nextFits
    exact nextFits
  have one := conditions.ring.lookahead
  have offsetLe : offset ≤ 1 := by
    rw [one] at within
    exact within
  refine ⟨?_, wellFormed.nodup, wellFormed.inRange, ?_, few, ?_⟩
  · -- `SLOTS_PER_EPOCH` attesters give every slot of the epoch a member, so its draw ends.
    have drawn := ends offset within post ok capped few
    have big := slots_le_active_of_upgradeToPqMergedLookahead conditions.ring.three orbit ok
      offsetLe (live offset within)
    rw [epoch] at drawn big
    have perEpoch : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
      have := conditions.slots
      simp [zero] at this
    intro seed seedOk slot slotEpoch members found
    have nonEmpty := size_slotCommitteeMembers_pos perEpoch (by rw [slotEpoch]; exact big) found
    exact drawn seed seedOk slot slotEpoch members found (Nat.pos_iff_ne_zero.mp nonEmpty)
  · -- The epoch drawn is the upgrade epoch or the next, both in the window of the ring.
    intro pq
    refine (ring pq _).mpr ?_
    have size : UInt64.size = 2 ^ 64 := rfl
    have offsetNat : offset.toUInt64.toNat = offset := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by omega)]
    have sumNat := Base.Uint64.toNat_add_of_lt (a := getCurrentEpoch pre)
      (b := offset.toUInt64) (by rw [offsetNat]; omega)
    unfold inWindow
    rw [epochPost, sumNat, offsetNat]
    omega
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sizeLe))
      conditions.loadRoom.2.2

/-! ## The obligations on a run -/

/-- On a run, the upgrade to PQ meets its obligations at a due Heze state.

The builder debt invariant covers the payments.

`MergeRatio` and the budget cover the quorum.

The draws are `PqUpgradeDrawsEnd`, the premise that stays open. -/
theorem PqUpgradeObligations.of_run {pre : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (counted : elapsed ≤ epochs)
    (ratio : MergeRatio (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (covered : BuilderDebtCovered pre (by decide)) (draws : PqUpgradeDrawsEnd config pre)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat) :
    PqUpgradeObligations config pre := by
  intro m merge
  have summed := effectiveBalanceSum_merged_le conditions holds counted ratio merge
  have sizeLe : m.validators.data.size ≤ start.load :=
    (mergeConsolidationRegistrations_keeps ⟨conditions.caps.compounding, conditions.caps.pq⟩
      merge).1 ▸ holds.size_le
  -- The filter of the upgrade keeps the builders, their payments and the slots.
  have filtered : BuilderDebtCovered (removeUnfinalizedPqRegistrations pre) (by decide) :=
    covered.of_frame (state := pre) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨mergedPayments_named filtered merge, mergedQuorum_exists conditions sizeLe summed,
    mergedDraws conditions holds shaped draws merge,
    mergedPtcDrawable conditions holds shaped draws orbit merge⟩

/-- On a run, the upgrade to PQ succeeds at a due Heze state.

Each fact it reads is a fact of the run, a fact of the preset, or the builder debt invariant.

Two premises stay open: the draws end, and the finalized epoch is not ahead of the current one. -/
theorem upgradeToPq_exists_ok_of_run_draws {pre : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (counted : elapsed ≤ epochs) (ended : (getCurrentEpoch pre).toNat ≤ lastEpoch)
    (registered : RegisteredValidatorsEligible pre (by decide))
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (room : 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    (fits : AttestingSetFits preset config)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    (ratio : MergeRatio (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (covered : BuilderDebtCovered pre (by decide))
    -- Registration is voluntary, and without a registered candidate the upgrade fails.
    (draws : PqUpgradeDrawsEnd config pre)
    -- `RunBounded` does not order the checkpoints, so the finalized epoch is a premise of its own.
    (finalized : PqFinalizedNotAhead pre) :
    ∃ post, upgradeToPq config pre = .ok post :=
  upgradeToPq_exists_ok_of_run conditions holds shaped counted ended registered stored room fits
    (PqUpgradeObligations.of_run conditions holds shaped counted ratio covered draws orbit)
    finalized

/-! ## The context of a run at a due Heze state -/

/-- The facts that a run has at a Heze state where the upgrade to PQ is due.

Some conditions of a run hold, and the state keeps the bounds of a run within them.

The state keeps its shape, each registered validator is eligible, and `MergeRatio` holds.

The finalized epoch is not ahead of the current epoch (`PqFinalizedNotAhead`).

They do not name the start of the run, so a run of any start reads the same context. -/
def PqUpgradeContext (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  ∃ (start : RunStart) (budget epochs lastEpoch elapsed : Nat),
    RunConditions preset config start budget epochs lastEpoch ∧
    RunBounded config start budget elapsed pre ∧ elapsed ≤ epochs ∧
    (getCurrentEpoch pre).toNat ≤ lastEpoch ∧ Shaped pre ∧
    RegisteredValidatorsEligible pre (by decide) ∧
    MergeRatio (⟨.hegota, pre⟩ : ForkedBeaconState preset) ∧
    PqFinalizedNotAhead pre

/-- In the context of a run, the upgrade to PQ succeeds when:

its draws end and each builder's debt is covered. -/
theorem upgradeToPq_exists_ok_of_context {pre : BeaconState preset .hegota}
    (pq : PqUpgradePreset preset config) (context : PqUpgradeContext config pre)
    (covered : BuilderDebtCovered pre (by decide)) (draws : PqUpgradeDrawsEnd config pre) :
    ∃ post, upgradeToPq config pre = .ok post := by
  obtain ⟨_, _, _, _, _, conditions, holds, counted, ended, shaped, registered, ratio, finalized⟩ :=
    context
  exact upgradeToPq_exists_ok_of_run_draws conditions holds shaped counted ended registered
    pq.stored pq.room pq.fits pq.orbit ratio covered draws finalized

end EthLib.Consensus
