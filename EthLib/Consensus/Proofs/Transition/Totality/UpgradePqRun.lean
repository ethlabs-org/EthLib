module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
public import EthLib.Consensus.Proofs.Transition.OrbitSizes
public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep
public import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
public import EthLib.Consensus.Proofs.UpgradeAttestingSets
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: the upgrades to Izar and to PQ succeed on a run

The upgrade to Izar rewrites the registry (izar fork.md, `upgrade_to_izar`).

`upgradeToIzar_exists_ok_of_run` leaves three obligations of it (`IzarUpgradeObligations`).

This file proves two of them from facts that a run already has.

- Each nonzero pending payment of the filtered state names a builder.
  The registration filter keeps the payments and the builders.
  A payment is part of what its builder owes.
  The builder debt invariant (`BuilderDebtCovered`) bounds that by the builder's balance.
  A builder with a positive balance is in the registry.
- The payment quorum of the filtered state is computed.
  The filter keeps the validator array, so its effective balances stay within the budget of the run.

The third is the draw of the proposers on the upgraded registry.

It also draws the payload timeliness committees of the upgrade epoch and the next (196f71028).

It draws them on the state after the proposers.

Their size and cap follow from the run.

Whether the draws end is a premise, as at every other upgrade.

They also need `SLOTS_PER_EPOCH` validators registered on the filtered state, in each epoch drawn.

Each is unslashed and active (`PqUpgradeReady`), so that each slot has a member of its committees.

Without any such validator the upgrade fails (`upgradeToIzarMerged_registered_candidate`).

Registration is voluntary, so no run fact gives those validators.

So `IzarUpgradeDrawsEnd` is a named premise.

The upgrade to PQ carries the Izar state, writes the attesting sets and draws again on the result.

Its draws read `SLOTS_PER_EPOCH` active, unslashed validators of the Izar state in each epoch drawn.

`PqUpgradeLiveAt` states this, and the end of the draws is the premise `PqUpgradeDrawsEnd`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The premise that stays open -/

/-- The draws of the upgrade to Izar, on the filtered state.

In each epoch that the upgrade draws for, `PqUpgradeReady` holds on the filtered state (196f71028).

It asks for `SLOTS_PER_EPOCH` registered, unslashed validators, active as the upgrade leaves them.

Given them, and the size and cap of the upgraded registry, the draws of that epoch end.

The upgrade draws on the filtered state, so the witnesses are read there.

The upgrade reads the state without its unfinalized registrations. -/
def IzarUpgradeDrawsEnd (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  ∀ m, removeUnfinalizedPqRegistrations pre = m →
    PqUpgradeReady m ∧
    (∀ delay out, computeValidators delay m = .ok out →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        -- `SLOTS_PER_EPOCH` registered, unslashed validators are active in the epoch.
        IzarUpgradeLiveAt m (getCurrentEpoch m + offset.toUInt64) →
        -- No effective balance is above the cap of the draw.
        --
        -- The registry holds at most `2^40` validators.
        (∀ validator ∈ out, validator.effectiveBalance.toNat ≤ drawCap preset .izar) →
        out.size ≤ 2 ^ 40 →
        ∀ post : BeaconState preset .izar, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          ProposersDrawEnd post (getCurrentEpoch m + offset.toUInt64)) ∧
    -- The payload timeliness committees of the epoch are drawn on the state after the proposers.
    --
    -- They end once their slot has a member, which `PqUpgradeReady` gives.
    ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      ∀ post, upgradeToIzarMergedLookahead config m = .ok post →
        (∀ validator ∈ post.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset .izar) →
        post.validators.data.size ≤ 2 ^ 40 →
        PtcDrawsEndOfMembers post (getCurrentEpoch m + offset.toUInt64)

/-- At least `SLOTS_PER_EPOCH` unslashed validators of an Izar state are active at an epoch.

Each of them has no exit.

The indices are distinct positions of the registry. -/
def PqUpgradeLiveAt (pre : BeaconState preset .izar) (epoch : Epoch) : Prop :=
  ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
    ∀ i ∈ indices, ∃ v : Validator, pre.validators.data[i]? = some v ∧ v.slashed = false ∧
      v.exitEpoch = FAR_FUTURE_EPOCH ∧ isActiveValidator v epoch = true

/-- The draws of the upgrade to PQ end, on the PQ state that it makes from an Izar state.

The upgrade draws the proposers and the payload timeliness committees again on that state.

It draws them from the attesting sets that it writes.

The candidates of those sets are the active, unslashed validators.

So it needs `SLOTS_PER_EPOCH` of them in each epoch that it draws for (`PqUpgradeLiveAt`).

Given them, and the size and cap of the registry, the draws end. -/
def PqUpgradeDrawsEnd (config : Config) (pre : BeaconState preset .izar) : Prop :=
  (∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    PqUpgradeLiveAt pre (getCurrentEpoch pre + offset.toUInt64)) ∧
  (∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    (∀ validator ∈ pre.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset .pq) →
    pre.validators.data.size ≤ 2 ^ 40 →
    ∀ post : BeaconState preset .pq, post.validators.data = pre.validators.data →
      post.randaoMixes.elements = pre.randaoMixes.elements →
      ProposersDrawEnd post (getCurrentEpoch pre + offset.toUInt64)) ∧
  ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    ∀ post, upgradeToPqLookahead config pre = .ok post →
      (∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset .pq) →
      post.validators.data.size ≤ 2 ^ 40 →
      PtcDrawsEndOfMembers post (getCurrentEpoch pre + offset.toUInt64)

/-- The facts of the preset that the upgrades to Izar and to PQ read on a run.

- The payment quorum is at least one Gwei, so the builder debt invariant holds along the run.
- A full core and a full orbit fit their lists.
- An orbit has at least `SLOTS_PER_EPOCH` seats, so the upgrade's sets fill every slot.

Each is proved for mainnet and minimal. -/
structure PqUpgradePreset (preset : Preset) (config : Config) : Prop where
  quorum : preset.PaymentQuorumPositive
  fits : AttestingSetFits preset config
  orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat

/-- The mainnet preset and configuration meet the facts of the upgrades to Izar and to PQ. -/
theorem PqUpgradePreset.mainnet : PqUpgradePreset Preset.mainnet Config.mainnet :=
  ⟨paymentQuorumPositive_presets.1, attestingSetFits_mainnet, by decide⟩

/-- The minimal preset and configuration meet the facts of the upgrades to Izar and to PQ. -/
theorem PqUpgradePreset.minimal : PqUpgradePreset Preset.minimal Config.minimal :=
  ⟨paymentQuorumPositive_presets.2, attestingSetFits_minimal, by decide⟩

/-- The index of each registration that the upgrade reads is a registered index. -/
theorem pqRegisteredIndices_contains {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration}
    (member : r ∈ getValidatorPqRegistrations pre) :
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

/-- A sufficient condition on the filtered state for the witnesses of `IzarUpgradeDrawsEnd`.

For each epoch that the upgrade draws for, `SLOTS_PER_EPOCH` distinct validators are active.

They are unslashed, and each holds a registration that the upgrade reads. -/
theorem PqUpgradeReady.of_registered {m : BeaconState preset .hegota}
    (witness : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, ∃ indices : List Nat,
      indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
      ∀ i ∈ indices, ∃ v : Validator, m.validators.data[i]? = some v ∧
        (∃ r ∈ getValidatorPqRegistrations m, r.validatorIndex.toNat = i) ∧
        v.slashed = false ∧ isActiveValidator v (getCurrentEpoch m + offset.toUInt64) = true) :
    PqUpgradeReady m := by
  intro offset within
  obtain ⟨indices, distinct, enough, each⟩ := witness offset within
  refine ⟨indices, distinct, enough, fun i listed => ?_⟩
  obtain ⟨v, found, ⟨r, member, named⟩, unslashed, active⟩ := each i listed
  refine ⟨v, found, named ▸ pqRegisteredIndices_contains member, unslashed, ?_⟩
  simp only [computeRegisteredValidator, isActiveValidator] at active ⊢
  exact active

/-! ## Without a registered candidate the upgrade fails -/

/-- A successful upgrade of a filtered state draws a proposer of its epoch.

That proposer is a registered, unslashed validator of the filtered state, active at the epoch.

A validator that is not registered exits at the upgrade epoch, so it is not active then.

So with no registered, unslashed, active validator the upgrade fails:

the draw has no candidate and `computeBalanceWeightedSelection` throws `noCandidates`. -/
theorem upgradeToIzarMerged_registered_candidate {m : BeaconState preset .hegota}
    {mid : BeaconState preset .izar} (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (ok : upgradeToIzarMerged config m = .ok mid) :
    ∃ (i : Nat) (v : Validator), m.validators.data[i]? = some v ∧
      (pqRegisteredIndices m).contains i = true ∧ v.slashed = false ∧
      isActiveValidator (computeRegisteredValidator m v) (getCurrentEpoch m) = true := by
  obtain ⟨-, -, computed, -, -, -, slot, -, -, -, -, -, drawn⟩ := upgradeToIzarMerged_steps ok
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
  -- The proposer's validator on the upgraded registry comes from one of the filtered state.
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

/-- The upgrade to Izar fails when:

after the registration filter, no registered, unslashed validator is active at the upgrade epoch.

The proposer draw of that epoch then has no candidate. -/
theorem upgradeToIzar_ne_ok_of_no_candidate {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (none : ∀ m, removeUnfinalizedPqRegistrations pre = m →
      ∀ (i : Nat) (v : Validator), m.validators.data[i]? = some v →
        (pqRegisteredIndices m).contains i = true → v.slashed = false →
        isActiveValidator v (getCurrentEpoch m) = false)
    (post : BeaconState preset .izar) : upgradeToIzar config pre ≠ .ok post := by
  intro ok
  obtain ⟨m, mid, merge, upgraded, -⟩ := upgradeToIzar_merged ok
  obtain ⟨i, v, found, registered, unslashed, active⟩ :=
    upgradeToIzarMerged_registered_candidate slots upgraded
  have inactive := none m merge i v found registered unslashed
  exact Bool.false_ne_true (inactive.symm.trans active)

/-! ## The payments of the filtered state name builders -/

/-- On the filtered state, each nonzero pending payment names a builder of the registry.

The registration filter keeps the payments and the builders.

A payment is part of what its builder owes, which the builder's balance covers.

A builder with a positive balance is in the registry. -/
theorem mergedPayments_named {pre m : BeaconState preset .hegota}
    (covered : BuilderDebtCovered pre (by decide))
    (merge : removeUnfinalizedPqRegistrations pre = m) :
    ∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (m.builders (by decide)).data.size := by
  obtain ⟨-, -, builders, payments, -, -⟩ := removeUnfinalizedPqRegistrations_frame merge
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

/-! ## The filtered state keeps the effective balances within the budget -/

variable {start : RunStart} {budget epochs lastEpoch elapsed : Nat}

/-- On a run, the filtered state keeps the sum of the effective balances within the budget.

The filter writes only the registrations. -/
theorem effectiveBalanceSum_merged_le {pre m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (counted : elapsed ≤ epochs)
    (merge : removeUnfinalizedPqRegistrations pre = m) :
    effectiveBalanceSum m ≤ budget := by
  subst merge
  exact holds.effective_le conditions counted

/-- On a run, the payment quorum of the filtered state is computed.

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

/-- The upgrade to PQ up to the proposer lookahead fills the window of its epoch.

The epoch after its own fits in 64 bits, since the upgrade writes its set. -/
theorem RingHolds.of_upgradeToPqLookahead (three : preset.ATTESTING_SET_EPOCHS = 3)
    {pre : BeaconState preset .izar} {mid : BeaconState preset .pq}
    (ok : upgradeToPqLookahead config pre = .ok mid) :
    RingHolds mid (getCurrentEpoch mid).toNat ∧ (getCurrentEpoch pre).toNat + 1 < 2 ^ 64 := by
  unfold upgradeToPqLookahead at ok
  obtain ⟨sets, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨lookahead, -, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  -- The lookahead keeps the slot and every set read.
  obtain ⟨-, slot, hold⟩ := RingHolds.of_upgradeAttestingSets three setsOk (fun _ => rfl)
  refine ⟨RingHolds.window_eq ?_ (hold.of_setsKept .of_eq), ?_⟩
  · simp only [getCurrentEpoch, slot]
  · simpa [getCurrentEpoch] using upgradeAttestingSets_next setsOk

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
  simp only [AttestingSet.members_eq_mergeSort, List.length_mergeSort, List.length_append,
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

It needs `PqUpgradeLiveAt` on the Izar state, and an orbit of at least `SLOTS_PER_EPOCH` seats.

The live validators are candidates of the upgraded state.

The orbit holds `SLOTS_PER_EPOCH` of them, or every candidate. -/
theorem slots_le_active_of_upgradeToPqLookahead {pre : BeaconState preset .izar}
    {post : BeaconState preset .pq} (three : preset.ATTESTING_SET_EPOCHS = 3)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    (ok : upgradeToPqLookahead config pre = .ok post) {offset : Nat} (within : offset ≤ 1)
    (live : PqUpgradeLiveAt pre (getCurrentEpoch pre + offset.toUInt64)) :
    preset.SLOTS_PER_EPOCH.toNat ≤
      (getActiveValidatorIndices post (getCurrentEpoch pre + offset.toUInt64)).length := by
  unfold upgradeToPqLookahead at ok
  obtain ⟨sets, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨lookahead, -, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  obtain ⟨set, core, candidates, read, listed, drawn⟩ :=
    getAttestingSet_upgradeAttestingSets three setsOk within
  have distinct := (getAttestingCandidates_spec listed).1
  have bound := (computeAttestingSet_members_length drawn distinct).2
  -- Each live validator is a candidate of the PQ state, which has the validators of Izar.
  obtain ⟨indices, unique, enough, each⟩ := live
  have inside : ∀ i ∈ indices, i ∈ candidates.map UInt64.toNat := by
    intro i member
    obtain ⟨v, found, unslashed, -, active⟩ := each i member
    exact mem_toNat_getAttestingCandidates listed (by exact found) active unslashed
  have counted : indices.length ≤ candidates.length := by
    have := (unique.subperm inside).length_le
    simpa using this
  have read' : getAttestingSet sets (Nat.le_refl _) (getCurrentEpoch pre + offset.toUInt64) =
      .ok set := read
  unfold getActiveValidatorIndices
  rw [dite_eq_left (show Fork.pq ≤ Fork.pq from Nat.le_refl _)]
  split
  · rename_i got heq
    obtain rfl := Except.ok.inj (heq.symm.trans read')
    omega
  · rename_i heq
    exact absurd (heq.symm.trans read') (by simp)

/-! ## The draws of the upgrade to Izar -/

/-- Before PQ, distinct positions of active validators are at most the active indices. -/
theorem length_le_active_of_lt {fork : Fork} {state : BeaconState preset fork} {epoch : Epoch}
    (early : fork < .pq) {indices : List Nat} (distinct : indices.Nodup)
    (few : state.validators.data.size ≤ 2 ^ 40)
    (each : ∀ i ∈ indices, ∃ v, state.validators.data[i]? = some v ∧
      isActiveValidator v epoch = true) :
    indices.length ≤ (getActiveValidatorIndices state epoch).length := by
  have inside : ∀ i ∈ indices, i ∈ (getActiveValidatorIndices state epoch).map UInt64.toNat := by
    intro i member
    obtain ⟨v, found, active⟩ := each i member
    have lt : i < state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
    have toNat : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by
      have : UInt64.size = 2 ^ 64 := rfl
      omega)
    exact List.mem_map.mpr ⟨UInt64.ofNat i, mem_getActiveValidatorIndices_of_isActiveAt early
      (isActiveAt_eq_true_iff.mpr ⟨v, by rw [toNat]; exact found, active⟩), toNat⟩
  have := (distinct.subperm inside).length_le
  simpa using this

/-- The upgrade to Izar up to the lookahead holds `SLOTS_PER_EPOCH` active validators in an epoch.

It needs `IzarUpgradeLiveAt` there: the registered validators keep their activity. -/
theorem slots_le_active_of_upgradeToIzarMergedLookahead {m : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMergedLookahead config m = .ok post)
    (few : post.validators.data.size ≤ 2 ^ 40) {epoch : Epoch}
    (live : IzarUpgradeLiveAt m epoch) :
    preset.SLOTS_PER_EPOCH.toNat ≤ (getActiveValidatorIndices post epoch).length := by
  obtain ⟨-, -, computed, -⟩ := upgradeToIzarMergedLookahead_steps ok
  obtain ⟨indices, unique, enough, each⟩ := live
  refine enough.trans (length_le_active_of_lt (show Fork.izar < .pq by decide) unique few
    fun i member => ?_)
  obtain ⟨v, found, registered, -, active⟩ := each i member
  refine ⟨_, computeValidators_registered computed found registered, ?_⟩
  -- The keys are fields that activity does not read.
  simp only [isActiveValidator, upgradePqKeys_activationEpoch, upgradePqKeys_exitEpoch] at active ⊢
  exact active

/-- Each effective balance of a shaped state from Electra is within the cap of an Electra draw. -/
private theorem cap_of_shaped {fork : Fork} {pre : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .pq)
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (shaped : Shaped pre) :
    ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  intro v member
  have bounded := shaped.le_drawCap_of_electra electra early conditions.caps.compounding v
    member
  simp only [drawCap, electra, ↓reduceIte] at bounded
  exact UInt64.le_iff_toNat_le.mpr bounded

/-- On a run, the proposers of the upgrade epoch and its lookahead are drawable.

They are drawable on the registry that the upgrade to Izar gives the filtered state.

This holds under `IzarUpgradeDrawsEnd`.

The filter keeps the validator array, and the upgrade keeps its size, at most `2^40` on a run.

Each effective balance is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`, within the cap of the draw.

The filter and the upgrade keep every effective balance. -/
theorem mergedDraws {pre m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (draws : IzarUpgradeDrawsEnd config pre)
    (merge : removeUnfinalizedPqRegistrations pre = m) :
    ∀ delay out, computeValidators delay m = .ok out →
      ∀ post : BeaconState preset .izar, post.validators.data = out →
        post.randaoMixes.elements = m.randaoMixes.elements →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64) := by
  intro delay out outOk post validators mixes offset within
  have epoch := removeUnfinalizedPqRegistrations_epoch merge
  obtain ⟨live, drawn, -⟩ := draws m merge
  have mergedSize : m.validators.data.size = pre.validators.data.size :=
    (removeUnfinalizedPqRegistrations_positions merge).1
  have size := (computeValidators_spec outOk).1
  have few : out.size ≤ 2 ^ 40 := by
    rw [size, mergedSize]
    exact holds.size_le.trans conditions.load.2.2
  have cap := cap_of_shaped (by decide) (by decide) conditions shaped
  have mergedCap : ∀ v ∈ m.validators.data,
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
    subst merge
    exact cap
  -- The upgrade keeps each effective balance, so the cap of the draw holds.
  have capped : ∀ validator ∈ out, validator.effectiveBalance.toNat ≤ drawCap preset .izar := by
    intro validator member
    obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
    have hi : i < m.validators.data.size := size ▸ ho
    rw [(computeValidators_kept outOk i hi ho).2.1]
    have := UInt64.le_iff_toNat_le.mp (mergedCap _ (Array.getElem_mem hi))
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.izar), ↓reduceIte]
    exact this
  have ends := drawn delay out outOk offset within (live offset within) capped few post
    validators mixes
  rw [epoch] at ends
  exact ⟨validators ▸ few, ends⟩

/-- On a run, the payload timeliness committees of the upgrade epoch and the next are drawable.

They are drawable on the Izar state after the proposers, under `IzarUpgradeDrawsEnd` (196f71028).

Before PQ the draws read no attesting set.

Its registry has the size and cap of the run, as for the proposers. -/
theorem mergedPtcDrawable {pre m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (draws : IzarUpgradeDrawsEnd config pre)
    (merge : removeUnfinalizedPqRegistrations pre = m) :
    ∀ post, upgradeToIzarMergedLookahead config m = .ok post →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable post (getCurrentEpoch pre + offset.toUInt64) := by
  intro post ok offset within
  have epoch := removeUnfinalizedPqRegistrations_epoch merge
  obtain ⟨live, -, ends⟩ := draws m merge
  have mergedSize : m.validators.data.size = pre.validators.data.size :=
    (removeUnfinalizedPqRegistrations_positions merge).1
  obtain ⟨-, -, computed, -⟩ := upgradeToIzarMergedLookahead_steps ok
  have size := (computeValidators_spec computed).1
  have sizeLe : post.validators.data.size ≤ start.load := by
    rw [size, mergedSize]
    exact holds.size_le
  have few : post.validators.data.size ≤ 2 ^ 40 := sizeLe.trans conditions.load.2.2
  have cap := cap_of_shaped (by decide) (by decide) conditions shaped
  have mergedCap : ∀ v ∈ m.validators.data,
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
    subst merge
    exact cap
  have capped : ∀ validator ∈ post.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset .izar := by
    intro validator member
    obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
    have hi : i < m.validators.data.size := size ▸ ho
    rw [(computeValidators_kept computed i hi ho).2.1]
    have := UInt64.le_iff_toNat_le.mp (mergedCap _ (Array.getElem_mem hi))
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.izar), ↓reduceIte]
    exact this
  have wellFormed := AttestingSetsWellFormed.of_lt (by decide) post
  refine ⟨?_, wellFormed.nodup, wellFormed.inRange, fun pq => absurd pq (by decide), few, ?_⟩
  · -- `SLOTS_PER_EPOCH` active validators give every slot of the epoch a member, so its draw ends.
    have drawn := ends offset within post ok capped few
    have big := slots_le_active_of_upgradeToIzarMergedLookahead ok few (live offset within)
    rw [epoch] at drawn big
    have perEpoch : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
      have := conditions.slots
      simp [zero] at this
    intro seed seedOk slot slotEpoch members found
    have nonEmpty := size_slotCommitteeMembers_pos perEpoch (by rw [slotEpoch]; exact big) found
    exact drawn seed seedOk slot slotEpoch members found (Nat.pos_iff_ne_zero.mp nonEmpty)
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sizeLe))
      conditions.loadRoom.2.2

/-! ## The obligations of the upgrade to Izar on a run -/

/-- On a run, the upgrade to Izar meets its obligations at a due Heze state.

The builder debt invariant covers the payments.

The budget covers the quorum.

The draws are `IzarUpgradeDrawsEnd`, the premise that stays open. -/
theorem IzarUpgradeObligations.of_run {pre : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (counted : elapsed ≤ epochs)
    (covered : BuilderDebtCovered pre (by decide)) (draws : IzarUpgradeDrawsEnd config pre) :
    IzarUpgradeObligations config pre := by
  intro m merge
  have summed := effectiveBalanceSum_merged_le conditions holds counted merge
  have sizeLe : m.validators.data.size ≤ start.load :=
    (removeUnfinalizedPqRegistrations_positions merge).1 ▸ holds.size_le
  exact ⟨mergedPayments_named covered merge, mergedQuorum_exists conditions sizeLe summed,
    mergedDraws conditions holds shaped draws merge,
    mergedPtcDrawable conditions holds shaped draws merge⟩

/-- On a run, the upgrade to Izar succeeds at a due Heze state.

Each fact it reads is a fact of the run, a fact of the preset, or the builder debt invariant.

Two premises stay open: the draws end, and the finalized epoch is not ahead of the current one. -/
theorem upgradeToIzar_exists_ok_of_run_draws {pre : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (counted : elapsed ≤ epochs) (ended : (getCurrentEpoch pre).toNat ≤ lastEpoch)
    (covered : BuilderDebtCovered pre (by decide))
    -- Registration is voluntary, and without a registered candidate the upgrade fails.
    (draws : IzarUpgradeDrawsEnd config pre)
    -- `RunBounded` does not order the checkpoints, so the finalized epoch is a premise of its own.
    (finalized : PqFinalizedNotAhead pre) :
    ∃ post, upgradeToIzar config pre = .ok post :=
  upgradeToIzar_exists_ok_of_run conditions ended
    (IzarUpgradeObligations.of_run conditions holds shaped counted covered draws) finalized

/-- The facts that a run has at a Heze state where the upgrade to Izar is due.

Some conditions of a run hold, and the state keeps the bounds of a run within them.

The state keeps its shape.

The finalized epoch is not ahead of the current epoch (`PqFinalizedNotAhead`).

They do not name the start of the run, so a run of any start reads the same context. -/
def IzarUpgradeContext (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  ∃ (start : RunStart) (budget epochs lastEpoch elapsed : Nat),
    RunConditions preset config start budget epochs lastEpoch ∧
    RunBounded config start budget elapsed pre ∧ elapsed ≤ epochs ∧
    (getCurrentEpoch pre).toNat ≤ lastEpoch ∧ Shaped pre ∧
    PqFinalizedNotAhead pre

/-- In the context of a run, the upgrade to Izar succeeds when:

its draws end and each builder's debt is covered. -/
theorem upgradeToIzar_exists_ok_of_context {pre : BeaconState preset .hegota}
    (context : IzarUpgradeContext config pre)
    (covered : BuilderDebtCovered pre (by decide)) (draws : IzarUpgradeDrawsEnd config pre) :
    ∃ post, upgradeToIzar config pre = .ok post := by
  obtain ⟨_, _, _, _, _, conditions, holds, counted, ended, shaped, finalized⟩ := context
  exact upgradeToIzar_exists_ok_of_run_draws conditions holds shaped counted ended covered draws
    finalized

/-! ## The draws of the upgrade to PQ -/

/-- The upgrade to PQ up to the lookahead keeps the registry and the slot of the Izar state. -/
theorem upgradeToPqLookahead_validators {pre : BeaconState preset .izar}
    {post : BeaconState preset .pq} (ok : upgradeToPqLookahead config pre = .ok post) :
    post.validators.data = pre.validators.data ∧ post.slot = pre.slot := by
  unfold upgradeToPqLookahead at ok
  obtain ⟨sets, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨lookahead, -, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  rw [upgradeAttestingSets_frame setsOk]
  exact ⟨rfl, rfl⟩

/-- The liveness of the upgrade to Izar gives that of the upgrade to PQ on the Izar state it makes.

A registered validator keeps its activation, exit and slashing through `compute_validators`.

Each epoch's `SLOTS_PER_EPOCH` registered, unslashed, active validators stay so on the Izar state.

A registration is only eligible for a validator with no exit, so none of them has one.

When `IZAR_FORK_EPOCH = PQ_FORK_EPOCH` the upgrade to PQ reads that state at the same slot.

So the first part of `PqUpgradeDrawsEnd` follows from `IzarUpgradeDrawsEnd`. -/
theorem PqUpgradeLiveAt.of_upgradeToIzar {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    (registered : RegisteredValidatorsEligible.Eligible pre (by decide))
    (live : ∀ m, removeUnfinalizedPqRegistrations pre = m → PqUpgradeReady m) :
    ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      PqUpgradeLiveAt post (getCurrentEpoch post + offset.toUInt64) := by
  intro offset within
  obtain ⟨m, mid, merge, mok, rfl⟩ := upgradeToIzar_merged ok
  obtain ⟨-, -, computed, -, -, -, slot, -⟩ := upgradeToIzarMerged_steps mok
  have epoch : getCurrentEpoch mid = getCurrentEpoch m := by simp only [getCurrentEpoch, slot]
  have kept := registered.removeUnfinalizedPqRegistrations
  obtain ⟨indices, unique, enough, each⟩ := live m merge offset within
  refine ⟨indices, unique, enough, fun i member => ?_⟩
  obtain ⟨v, found, isRegistered, unslashed, active⟩ := each i member
  -- The registration of `i` was a registration before the filter, so `i` had no exit there.
  obtain ⟨r, listed, named⟩ := mem_pqRegisteredIndices isRegistered
  obtain ⟨u, uFound, far, -⟩ := kept r (by rw [← merge] at listed; exact listed)
  rw [named] at uFound
  obtain ⟨w, wFound, same⟩ := removeUnfinalizedPqRegistrations_exit merge u uFound
  rw [Option.some.inj (wFound.symm.trans found)] at same
  refine ⟨_, computeValidators_registered computed found isRegistered, ?_, ?_, ?_⟩
  · rw [upgradePqKeys_slashed]
    exact unslashed
  · rw [upgradePqKeys_exitEpoch]
    exact same.trans far
  · -- The keys are fields that activity does not read.
    rw [epoch]
    simp only [isActiveValidator, upgradePqKeys_activationEpoch,
      upgradePqKeys_exitEpoch] at active ⊢
    exact active

/-- On a run, the upgrade to PQ draws its proposers and payload timeliness committees.

Both are drawable on the PQ state, under `PqUpgradeDrawsEnd`.

The registry has the size and cap of the run. -/
theorem pqDrawable {pre : BeaconState preset .izar}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    (draws : PqUpgradeDrawsEnd config pre) :
    (∀ post : BeaconState preset .pq, post.validators.data = pre.validators.data →
      post.randaoMixes.elements = pre.randaoMixes.elements →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
    ∀ post, upgradeToPqLookahead config pre = .ok post →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable post (getCurrentEpoch pre + offset.toUInt64) := by
  obtain ⟨live, proposers, ends⟩ := draws
  have sizeLe := holds.size_le
  have few : pre.validators.data.size ≤ 2 ^ 40 := sizeLe.trans conditions.load.2.2
  have cap := cap_of_shaped (by decide) (by decide) conditions shaped
  have capped : ∀ validator ∈ pre.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset .pq := by
    intro validator member
    have := UInt64.le_iff_toNat_le.mp (cap validator member)
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.pq), ↓reduceIte]
    exact this
  refine ⟨fun post validators mixes offset within =>
    ⟨validators ▸ few, proposers offset within capped few post validators mixes⟩, ?_⟩
  intro post ok offset within
  obtain ⟨validators, slot⟩ := upgradeToPqLookahead_validators ok
  have postCapped : ∀ validator ∈ post.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset .pq := validators ▸ capped
  have postFew : post.validators.data.size ≤ 2 ^ 40 := validators ▸ few
  have wellFormed := upgradeToPqLookahead_attestingSetsWellFormed ok
  obtain ⟨ring, nextFits⟩ := RingHolds.of_upgradeToPqLookahead conditions.ring.three ok
  have epochPost : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot]
  have one := conditions.ring.lookahead
  have offsetLe : offset ≤ 1 := by
    rw [one] at within
    exact within
  refine ⟨?_, wellFormed.nodup, wellFormed.inRange, ?_, postFew, ?_⟩
  · -- `SLOTS_PER_EPOCH` attesters give every slot of the epoch a member, so its draw ends.
    have drawn := ends offset within post ok postCapped postFew
    have big := slots_le_active_of_upgradeToPqLookahead conditions.ring.three orbit ok
      offsetLe (live offset within)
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
  · rw [validators]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sizeLe))
      conditions.loadRoom.2.2

/-- The facts that a run has at an Izar state where the upgrade to PQ is due.

Some conditions of a run hold, and the state keeps the bounds of a run within them.

The state keeps its shape. -/
def PqUpgradeContext (config : Config) (pre : BeaconState preset .izar) : Prop :=
  ∃ (start : RunStart) (budget epochs lastEpoch elapsed : Nat),
    RunConditions preset config start budget epochs lastEpoch ∧
    RunBounded config start budget elapsed pre ∧ elapsed ≤ epochs ∧
    (getCurrentEpoch pre).toNat ≤ lastEpoch ∧ Shaped pre

/-- In the context of a run, the upgrade to PQ succeeds when its draws end.

The facts of the preset give the fit of the attesting sets and an orbit of `SLOTS_PER_EPOCH`. -/
theorem upgradeToPq_exists_ok_of_context {pre : BeaconState preset .izar}
    (pq : PqUpgradePreset preset config) (context : PqUpgradeContext config pre)
    (draws : PqUpgradeDrawsEnd config pre) :
    ∃ post, upgradeToPq config pre = .ok post := by
  obtain ⟨start, budget, epochs, lastEpoch, elapsed, conditions, holds, counted, ended, shaped⟩ :=
    context
  have epochRoomC := conditions.epochRoom
  have slotRoomC := conditions.slotRoom
  have slotMul : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤
      (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  have slots : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
    have := conditions.slots
    simp [zero] at this
  obtain ⟨drawable, ptcDrawable⟩ := pqDrawable conditions holds shaped pq.orbit draws
  exact upgradeToPq_exists_ok (cap_of_shaped (by decide) (by decide) conditions shaped) slots
    (by omega)
    conditions.lookahead (by omega) (by omega) pq.fits (by rw [conditions.ring.three]; decide)
    drawable ptcDrawable

end EthLib.Consensus
