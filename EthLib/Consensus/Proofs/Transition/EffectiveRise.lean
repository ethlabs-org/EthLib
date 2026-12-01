module

public import EthLib.Consensus.Proofs.Transition.BalanceDrift
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.PreElectraCrossing
import EthLib.Consensus.Proofs.DirectSafety.Hashes
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
import EthLib.Consensus.Proofs.Transition.Totality.SupplyBeforeAltair
import EthLib.Base.Proofs.Forall2
import Mathlib.Order.Interval.Finset.Nat
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.DepositCarry
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.Withdrawals
import Batteries.Data.UInt

/-!
# The rise of the effective balances over the end of an epoch

The effective balances of the validators active in the next epoch rise by at most a gain.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The rise of an effective balance over the end of an epoch -/

/-- Each priced inclusion names a previous signer and the block that recorded its vote. -/
private theorem inclusionRead {g z : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g z) {J : BeaconState preset z.fork} (early : z.fork < .altair)
    (later : getCurrentEpoch J ≠ GENESIS_EPOCH)
    (epoch : getCurrentEpoch J = getCurrentEpoch z.state)
    (kept : recentPending J early false = recentPending z.state early false)
    {votes : Array (PendingAttestation preset)} {signers : List (List ValidatorIndex)}
    (source : getMatchingSourceAttestations J early (getPreviousEpoch J) = .ok votes)
    (mapped : votes.toList.mapM (getPendingAttestingIndices J) = .ok signers)
    {v : ValidatorIndex} {u : PendingAttestation preset} (inside : v.toNat < J.validators.data.size)
    (chosen : (earliestInclusions J.validators.data.size (votes.zip signers.toArray)).getD
      v.toNat none = some u) :
    let k := u.data.slot.toNat + u.inclusionDelay.toNat
    isActiveAt J (getPreviousEpoch J) v.toNat = true ∧
      (getPreviousEpoch J).toNat * preset.SLOTS_PER_EPOCH.toNat ≤ k ∧ k ≤ z.state.slot.toNat ∧
      history.ReadsBlockProposer k u.proposerIndex := by
  obtain ⟨k, _, selected, _, _⟩ := (earliestInclusions_getD inside).2 u chosen
  have listed := List.getElem_mem (l := attestationsListing (votes.zip signers.toArray).toList
    v.toNat) (n := k) (by assumption)
  rw [selected] at listed
  obtain ⟨⟨vote, indices⟩, included, rfl⟩ := List.mem_map.mp listed
  obtain ⟨pair, signed⟩ := List.mem_filter.mp included
  have paired : (vote, indices) ∈ votes.toList.zip signers := by simpa using pair
  obtain ⟨member, read⟩ := List.forall₂_zip (forall₂_mem_of_mapM_ok mapped) paired
  obtain ⟨idx, signer, eq⟩ := List.any_eq_true.mp signed
  obtain rfl : idx = v := UInt64.toNat_inj.mp (beq_iff_eq.mp eq)
  have active := isActiveAt_of_getPendingAttestingIndices read signer
  have different : getPreviousEpoch J ≠ getCurrentEpoch J := by
    intro same
    have prev := getPreviousEpoch_toNat J
    rw [same] at prev
    exact later (UInt64.toNat_inj.mp (by change (getCurrentEpoch J).toNat = 0; omega))
  rw [getMatchingSourceAttestations_eq_ok early (.inl rfl), ite_eq_right different,
    Except.ok.injEq] at source
  have pending : vote ∈ recentPending z.state early false := by
    rw [← kept]
    simpa [recentPending, ← source] using member
  obtain ⟨slot, target, low, high, block⟩ :=
    history.pendingProvenance genesis early false vote pending
  have prev : getPreviousEpoch J = getPreviousEpoch z.state := congrArg (saturatingSub · 1) epoch
  simp only [Bool.false_eq_true, ↓reduceIte] at target
  rw [← slot, target, ← prev] at active
  exact ⟨active, by rwa [target, ← prev] at low, high, block⟩

/-- Positive recipients of either kind share the block slots of at most two epochs. -/
private theorem recipientWindow {g z : ForkedBeaconState preset} (history : Run config checks g z)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (A : Finset ValidatorIndex)
    (seen : ∀ v ∈ A, ∃ k, (getPreviousEpoch z.state).toNat * preset.SLOTS_PER_EPOCH.toNat ≤ k ∧
      k ≤ z.state.slot.toNat ∧ history.ReadsBlockProposer k v) :
    A.card ≤ 2 * preset.SLOTS_PER_EPOCH.toNat := by
  classical
  let first := (getPreviousEpoch z.state).toNat * preset.SLOTS_PER_EPOCH.toNat
  let slot (v : ValidatorIndex) := if member : v ∈ A then (seen v member).choose else 0
  have hit {v} (member : v ∈ A) : first ≤ slot v ∧ slot v ≤ z.state.slot.toNat ∧
      history.ReadsBlockProposer (slot v) v := by
    simpa only [slot, dite_eq_left member] using (seen v member).choose_spec
  have counted := Finset.card_le_card_of_injOn (s := A) (t := Finset.Icc first z.state.slot.toNat)
    slot (fun v mem => Finset.mem_Icc.mpr ⟨(hit mem).1, (hit mem).2.1⟩)
    (fun v mem w other eq => history.readsBlockProposer_unique (hit mem).2.2 (eq ▸ (hit other).2.2))
  have previous := getPreviousEpoch_toNat z.state
  have epochLe : (getCurrentEpoch z.state).toNat ≤ (getPreviousEpoch z.state).toNat + 1 := by omega
  have bound := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat epochLe
  rw [Nat.add_mul, Nat.one_mul] at bound
  have last := Nat.lt_div_mul_add (a := z.state.slot.toNat) positive
  rw [← getCurrentEpoch_toNat z.state] at last
  simp only [Nat.card_Icc, first] at counted
  omega

/-- A proposer share spends at most the base of its signer, counted once across all recipients. -/
private theorem inclusionBudget (shares : List (ValidatorIndex × PendingAttestation preset × Gwei))
    (recipients : Finset ValidatorIndex) (previous : Finset Nat) (base : Nat → Nat)
    (distinct : (shares.map fun s => s.1.toNat).Nodup)
    (priced : ∀ s ∈ shares, s.1.toNat ∈ previous ∧ s.2.2.toNat ≤ base s.1.toNat) :
    ∑ w ∈ recipients, (shares.map fun s => if s.2.1.proposerIndex = w then
        s.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat else 0).sum ≤
      ∑ i ∈ previous, base i := by
  classical
  induction shares generalizing previous with
  | nil => simp
  | cons s rest ih =>
    obtain ⟨unused, tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨inside, weight⟩ := priced s List.mem_cons_self
    have later := ih (previous.erase s.1.toNat) tail fun t mem => by
      have ne : t.1.toNat ≠ s.1.toNat := fun eq => unused (List.mem_map.mpr ⟨t, mem, eq⟩)
      exact ⟨Finset.mem_erase.mpr ⟨ne, (priced t (List.mem_cons_of_mem _ mem)).1⟩,
        (priced t (List.mem_cons_of_mem _ mem)).2⟩
    -- Only the actual proposer can receive the first signer's share.
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, Finset.sum_ite_eq]
    rw [← Finset.add_sum_erase _ _ inside]
    exact Nat.add_le_add (by split <;> first | exact (Nat.div_le_self _ _).trans weight | omega)
      later

/-- A validator newly slashed on one branch is still eligible for the other branch's budget. -/
private theorem slashableBudget {R z P : ForkedBeaconState preset} (toZ : Run config checks R z)
    (toP : Run config checks R P) (ez : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (ep : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (far : getCurrentEpoch R.state < FAR_FUTURE_EPOCH) (ordered : ExitsOrdered P.state)
    (kept : WithdrawableKept R.state P.state) (keys : Finset ValidatorIndex)
    (eligible : ∀ i ∈ keys, ∃ v, R.state.validators.data[i.toNat]? = some v ∧
      v.activationEpoch ≤ getCurrentEpoch R.state ∧ getCurrentEpoch R.state < v.withdrawableEpoch) :
    ∑ i ∈ keys, effectiveAt z i.toNat ≤ ∑ j ∈ (Finset.range P.state.validators.data.size).filter
      (fun j => (P.state.validators.data[j]?).any (fun v =>
        v.activationEpoch ≤ getCurrentEpoch P.state &&
          getCurrentEpoch P.state < v.withdrawableEpoch)),
      effectiveAt P j := by
  calc ∑ i ∈ keys, effectiveAt z i.toNat = ∑ i ∈ keys, effectiveAt P i.toNat := by
        apply Finset.sum_congr rfl
        intro i mem
        obtain ⟨_, read, _⟩ := eligible i mem
        have old := (Array.getElem?_eq_some_iff.mp read).1
        exact (toZ.effectiveKept_of_same_epoch ez _ old).trans
          (toP.effectiveKept_of_same_epoch ep _ old).symm
    _ = ∑ j ∈ keys.image UInt64.toNat, effectiveAt P j :=
        (Finset.sum_image fun _ _ _ _ eq => UInt64.toNat_inj.mp eq).symm
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset
        intro j mem
        obtain ⟨i, m, rfl⟩ := Finset.mem_image.mp mem
        obtain ⟨v, read, activated, live⟩ := eligible i m
        obtain ⟨w, found, life⟩ := toP.registryLifecycle.validators _ v read
        have activation := life.activationEpoch (fun eq => by
          rw [eq] at activated
          exact (Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp far))
            (UInt64.le_iff_toNat_le.mp activated))
        have wd : getCurrentEpoch R.state < w.withdrawableEpoch := by
          by_cases exited : v.exitEpoch = FAR_FUTURE_EPOCH
          · have active : isActiveAt R.state (getCurrentEpoch R.state) i.toNat = true :=
              isActiveAt_eq_true_iff.mpr ⟨v, read, by
                simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, exited]
                exact ⟨activated, far⟩⟩
            have same := activeKept_of_chainSteps toP.chainSteps _
              (getCurrentEpoch_le_activityFixedEpoch _) i.toNat
            rw [← same] at active
            obtain ⟨u, found', active'⟩ := isActiveAt_eq_true_iff.mp active
            rw [found, Option.some.injEq] at found'; subst u
            simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active'
            exact UInt64.lt_of_lt_of_le active'.2 (ordered w (Array.mem_of_getElem? found))
          · exact UInt64.lt_of_lt_of_le live (kept _ v w read found exited).1
        simp only [Finset.mem_filter, Finset.mem_range, found, Option.any_some,
          Bool.and_eq_true, decide_eq_true_eq, ep, activation]
        exact ⟨(Array.getElem?_eq_some_iff.mp found).1, activated, wd⟩

/-- Positive block and inclusion credits share one slot window and one proposer budget. -/
private theorem phase0RecipientBudget {g R z : ForkedBeaconState preset}
    (history : Run config checks g R)
    (toZ : Run config checks R z) (same : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (credited : Finset ValidatorIndex)
    (pc : ValidatorIndex → Nat) (off : ∀ w ∉ credited, pc w = 0) {whistle : Nat}
    (paid : ∑ w ∈ credited, pc w ≤ whistle)
    (shares : List (ValidatorIndex × PendingAttestation preset × Gwei))
    (previous : Finset Nat) (base : Nat → Nat) (distinct : (shares.map fun s => s.1.toNat).Nodup)
    (priced : ∀ s ∈ shares, s.1.toNat ∈ previous ∧ s.2.2.toNat ≤ base s.1.toNat) :
    let seen w := ∃ k, (getPreviousEpoch z.state).toNat * preset.SLOTS_PER_EPOCH.toNat ≤ k ∧
      k ≤ z.state.slot.toNat ∧ (history.append toZ).ReadsBlockProposer k w
    let incl w := (shares.map fun s => if s.2.1.proposerIndex = w then
      s.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat else 0).sum
    (∀ w, 0 < pc w → ∃ k, toZ.ReadsBlockProposer k w) → (∀ s ∈ shares, seen s.2.1.proposerIndex) →
    ∃ A : Finset ValidatorIndex, (∀ w, w ∈ A ↔ 0 < pc w + incl w) ∧
      A.card ≤ 2 * preset.SLOTS_PER_EPOCH.toNat ∧
      ∑ w ∈ A, (pc w + incl w) ≤ (∑ i ∈ previous, base i) + whistle := by
  classical
  intro seen incl blocks votes
  let proposers := (shares.map fun s => s.2.1.proposerIndex).toFinset
  have zero {w} (absent : w ∉ proposers) : incl w = 0 := by
    apply List.sum_eq_zero_iff.mpr
    intro a member
    obtain ⟨s, mem, rfl⟩ := List.mem_map.mp member
    exact ite_eq_right fun eq => absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, mem, eq⟩))
  let A := (credited ∪ proposers).filter fun w => 0 < pc w + incl w
  have members (w) : w ∈ A ↔ 0 < pc w + incl w := by
    refine ⟨fun mem => (Finset.mem_filter.mp mem).2, fun pos => Finset.mem_filter.mpr ⟨?_, pos⟩⟩
    by_contra absent
    rw [Finset.mem_union, not_or] at absent
    simp [off w absent.1, zero absent.2] at pos
  refine ⟨A, members, recipientWindow (history.append toZ) positive A ?_, ?_⟩
  · intro w mem
    by_cases nonzero : 0 < pc w
    · obtain ⟨k, read⟩ := blocks w nonzero
      refine ⟨k, ?_, ?_, (history.readsBlockProposer_append toZ).mpr (.inr read)⟩
      all_goals
        obtain ⟨_, s, t, _, _, _, ok, _, member, rfl, _⟩ := read
        obtain ⟨pre, post, _⟩ := toZ.contains_split _ member
        rw [(processBlock_parentRoot (applySignedBlock_ok ok).2.1).1]
      · -- The suffix starts in the current epoch, after the start of the previous epoch.
        apply Nat.le_trans _ pre.slot_le
        apply Nat.le_trans (Nat.mul_le_mul_right _
          (UInt64.le_iff_toNat_le.mp (getPreviousEpoch_le _)))
        rw [same, getCurrentEpoch_toNat]
        exact Nat.div_mul_le_self _ _
      · simpa only [(frame_processBlock (applySignedBlock_ok ok).2.1).slot] using post.slot_le
    have inVotes : w ∈ proposers := by
      by_contra absent
      have pos := (members w).mp mem
      rw [zero absent] at pos
      omega
    obtain ⟨s, listed, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inVotes)
    exact votes s listed
  · have one : ∑ w ∈ A, pc w ≤ ∑ w ∈ credited, pc w := by
      calc ∑ w ∈ A, pc w = ∑ w ∈ A ∩ credited, pc w := by
            exact (Finset.sum_subset Finset.inter_subset_left fun w mem missed =>
              off w fun inside => missed (Finset.mem_inter.mpr ⟨mem, inside⟩)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have two := inclusionBudget shares A previous base distinct priced
    change ∑ w ∈ A, incl w ≤ _ at two
    rw [Finset.sum_add_distrib]
    omega

/-- A Phase 0 vote component pays at most the scaled base, including in an inactivity leak. -/
private theorem componentRise {f : Fork} {J : BeaconState preset f}
    {votes : Array (PendingAttestation preset)} {r p : Array Gwei}
    (ran : getAttestationComponentDeltas J votes = .ok (r, p)) (within : J.RegistryWithinLimit)
    {j : Nat} (inside : j < J.validators.data.size) {base : Nat}
    (price : ∀ t b, getTotalActiveBalance J = .ok t → getBaseReward J t j.toUInt64 = .ok b →
      b.toNat ≤ base)
    (active : ∀ signers, getUnslashedAttestingIndices J votes = .ok signers →
      ∀ v ∈ signers, isActiveAt J (getPreviousEpoch J) v.toNat = true) :
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let num := max 1 ((∑ i ∈ (Finset.range J.validators.data.size).filter
      (fun i => isActiveAt J (getPreviousEpoch J) i = true), effectiveAt ⟨f, J⟩ i) / inc)
    let den := max 1 (activeBalanceTotal J / inc)
    (r.getD j 0).toNat ≤ base * max num den / den := by
  intro inc num den
  obtain ⟨total, signers, weight, current, listed, sum, entries⟩ :=
    getAttestationComponentDeltas_getD within ran
  have top : weight.toNat / inc ≤ num := getTotalBalance_increments_le within sum fun v mem =>
    (mem_getActiveValidatorIndices within).mpr (isActiveAt_eq_true_iff.mp (active _ listed v mem))
  have dpos : 0 < den := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  obtain ⟨eligible, _, zero, pays⟩ := entries j inside
  cases eligible with
  | false => simp [(zero rfl).1]
  | true =>
    obtain ⟨b, found, signed, missed⟩ := pays rfl
    by_cases hit : j.toUInt64 ∈ signers
    · obtain ⟨leak, _, value, _⟩ := signed hit
      rw [value, getTotalActiveBalance_toNat current]
      have bp := price _ _ current found
      cases leak with
      | true =>
        refine bp.trans ((Nat.le_div_iff_mul_le dpos).mpr ?_)
        exact Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
      | false =>
        rcases Nat.eq_zero_or_pos (activeBalanceTotal J / inc) with empty | pos
        · simp [show activeBalanceTotal J / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 from empty]
        · have eq : den = activeBalanceTotal J / inc := Nat.max_eq_right pos
          rw [eq]
          exact Nat.div_le_div_right (Nat.mul_le_mul bp (top.trans (Nat.le_max_left _ _)))
    · simp [(missed hit).1]

/-- A signer receives at most one attester share, even when it also proposed inclusions. -/
private theorem signerShare_le (shares : List (ValidatorIndex × PendingAttestation preset × Gwei))
    (distinct : (shares.map fun s => s.1.toNat).Nodup) (j base : Nat)
    (priced : ∀ s ∈ shares, s.1.toNat = j → s.2.2.toNat ≤ base) :
    (shares.map fun s => if s.1.toNat = j then
      (s.2.2.toNat - s.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
        s.2.1.inclusionDelay.toNat else 0).sum ≤ base := by
  let indices := shares.map fun s => s.1.toNat
  calc _ ≤ (indices.map fun i => if i = j then base else 0).sum := by
          unfold indices
          rw [List.map_map]
          apply sum_map_le_sum_map
          intro s member
          dsimp
          split
          · rename_i eq
            exact (Nat.div_le_self _ _).trans
              ((Nat.sub_le _ _).trans (priced s member eq))
          · rfl
    _ = ∑ i ∈ indices.toFinset, (if i = j then base else 0) := by
          rw [List.sum_toFinset _ distinct]
    _ ≤ base := by simp only [Finset.sum_ite_eq']; split <;> omega

/-- Source, target and head each pay at most one scaled base, besides inclusion rewards. -/
private theorem phase0Reward {f : Fork} {J W : BeaconState preset f} (early : f < .altair)
    (later : getCurrentEpoch J ≠ GENESIS_EPOCH) (ran : processRewardsAndPenalties config J = .ok W)
    {votes : Array (PendingAttestation preset)} {signers : List ValidatorIndex}
    (source : getMatchingSourceAttestations J early (getPreviousEpoch J) = .ok votes)
    (listed : getUnslashedAttestingIndices J votes = .ok signers)
    (active : ∀ v ∈ signers, isActiveAt J (getPreviousEpoch J) v.toNat = true)
    {incl : Array Gwei × Array Gwei} (inclusions : getInclusionDelayDeltas J early = .ok incl)
    {j base : Nat} (inside : j < J.validators.data.size)
    (price : ∀ t b, getTotalActiveBalance J = .ok t → getBaseReward J t j.toUInt64 = .ok b →
      b.toNat ≤ base) :
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let num := max 1 ((∑ i ∈ (Finset.range J.validators.data.size).filter
      (fun i => isActiveAt J (getPreviousEpoch J) i = true), effectiveAt ⟨f, J⟩ i) / inc)
    let den := max 1 (activeBalanceTotal J / inc)
    actualBalanceAt ⟨f, W⟩ j ≤ actualBalanceAt ⟨f, J⟩ j + 3 * (base * max num den / den) +
      (incl.1.getD j 0).toNat := by
  intro inc num den
  obtain ⟨r, p, deltas, balances⟩ :=
    processRewardsAndPenalties_balances_of_lt_altair early later ran
  obtain ⟨s, t, h, _, _, src, tgt, hd, inclOk, _, entries⟩ := getAttestationDeltas_getD early deltas
  cases Except.ok.inj (inclusions.symm.trans inclOk)
  obtain ⟨_, srcRead, srcRun⟩ := bind_ok_iff.mp src
  cases Except.ok.inj (source.symm.trans srcRead)
  obtain ⟨target, targetRead, tgtRun⟩ := bind_ok_iff.mp tgt
  obtain ⟨head, headRead, hdRun⟩ := bind_ok_iff.mp hd
  have tgtSub := mem_of_getMatchingTargetAttestations early source targetRead
  have hdSub := mem_of_getMatchingHeadAttestations early targetRead headRead
  have component {a : Array (PendingAttestation preset)} {d : Array Gwei × Array Gwei}
      (sub : ∀ u ∈ a, u ∈ votes) (read : getAttestationComponentDeltas J a = .ok d) :
      (d.1.getD j 0).toNat ≤ base * max num den / den :=
    componentRise read (J.registryWithinLimit_of_lt (Nat.lt_trans early (by decide))) inside price
      fun _ found v mem => active v
        (mem_getUnslashedAttestingIndices_of_subset sub found listed v mem)
  have sLe := component (fun _ m => m) srcRun
  have tLe := component tgtSub tgtRun
  have hLe := component (fun u m => tgtSub u (hdSub u m)) hdRun
  have sum := (entries j inside).1
  obtain ⟨b, found, fits, result⟩ := (balances j).1 inside
  simp only [actualBalanceAt, found, result, Option.map_some, Option.getD_some,
    toNat_saturatingSub, toNat_add_of_lt fits]
  omega

/-- At a Phase 0 crossing after genesis, each inclusion is priced at the other branch's base.

Its proposer read belongs to the branch that counted the vote. -/
private theorem crossingInclusions {g R P z z' : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g R)
    (toZ : Run config checks R z) (toP : Run config checks R P)
    (epochZ : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (epochP : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (edge : advanceSlotAcross config checks z = .ok z')
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (fixed : z'.fork = z.fork) (early : z.fork < .altair)
    (later : getCurrentEpoch z.state ≠ GENESIS_EPOCH) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (credited : Finset ValidatorIndex) (pc : ValidatorIndex → Nat) (off : ∀ w ∉ credited, pc w = 0)
    {whistle : Nat} (paid : ∑ w ∈ credited, pc w ≤ whistle)
    (blocks : ∀ w, 0 < pc w → ∃ k, toZ.ReadsBlockProposer k w) :
    ∃ (W : BeaconState preset z.fork) (extra : ValidatorIndex → Nat) (A : Finset ValidatorIndex),
      (∀ w, w ∈ A ↔ 0 < pc w + extra w) ∧ A.card ≤ 2 * preset.SLOTS_PER_EPOCH.toNat ∧
      (∑ w ∈ A, (pc w + extra w)) ≤ (∑ i ∈ (Finset.range P.state.validators.data.size).filter
        (fun i => isActiveAt P.state (getPreviousEpoch P.state) i = true),
        ((getBaseReward P.state ((getTotalActiveBalance P.state).toOption.getD 0)
          i.toUInt64).toOption.getD 0).toNat) + whistle ∧
      (∀ j, j < R.state.validators.data.size →
        let total := (getTotalActiveBalance P.state).toOption.getD 0
        let base := ((getBaseReward P.state total j.toUInt64).toOption.getD 0).toNat
        let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        let num := max 1 ((∑ i ∈ (Finset.range P.state.validators.data.size).filter
          (fun i => isActiveAt P.state (getPreviousEpoch P.state) i = true), effectiveAt P i) / inc)
        let den := max 1 (total.toNat / inc)
        actualBalanceAt ⟨z.fork, W⟩ j ≤ actualBalanceAt z j +
          3 * (base * max num den / den) + base + extra j.toUInt64) ∧
      (∀ i v, z.state.validators.data[i]? = some v → effectiveAt z' i ≤ effectiveAt z i ∨
        (effectiveAt z i + preset.upwardBand < actualBalanceAt ⟨z.fork, W⟩ i ∧
          effectiveAt z' i ≤ actualBalanceAt ⟨z.fork, W⟩ i ∧
          effectiveAt z' i ≤ preset.MAX_EFFECTIVE_BALANCE.toNat)) := by
  obtain ⟨_, cached, J, _, W, _, _, _, _, _, _, _, _, _, cache, _, _, just, _, rewards,
    _, _, _, _, _, _, _, _, registry, balances, phase, point⟩ :=
    preElectraCrossing edge next fixed (Nat.lt_trans early (by decide))
  rw [(phase early).1] at rewards
  have ran : processRewardsAndPenalties config J = .ok W := EpochStage.action_cases.mp rewards
  have ej : getCurrentEpoch J = getCurrentEpoch z.state := congrArg (computeEpochAtSlot preset)
    ((processJustificationAndFinalization_slot (EpochStage.action_cases.mp just)).trans
      (frame_processSlot cache).slot)
  have nj : getCurrentEpoch J ≠ GENESIS_EPOCH := ej.trans_ne later
  obtain ⟨_, _, deltas, _⟩ := processRewardsAndPenalties_balances_of_lt_altair early nj ran
  obtain ⟨_, _, _, incl, _, _, _, _, inclOk, _, _⟩ := getAttestationDeltas_getD early deltas
  obtain ⟨_, votes, signers, attesters, t, source, mapped, among, total, shares,
    named, facts, entries⟩ :=
    getInclusionDelayDeltas_getD early inclOk
  have distinct := unslashedAmong_nodup among
  rw [← named, List.map_map] at distinct
  have reach (s) (mem : s ∈ shares) :
      let k := s.2.1.data.slot.toNat + s.2.1.inclusionDelay.toNat
      isActiveAt J (getPreviousEpoch J) s.1.toNat = true ∧
        (getPreviousEpoch J).toNat * preset.SLOTS_PER_EPOCH.toNat ≤ k ∧ k ≤ z.state.slot.toNat ∧
        (history.append toZ).ReadsBlockProposer k s.2.1.proposerIndex := by
    obtain ⟨chosen, read, _⟩ := facts s mem
    obtain ⟨_, found, _⟩ := bind_ok_iff.mp (by simpa only [getBaseReward] using read)
    exact inclusionRead genesis (history.append toZ) early nj ej ((phase early).2 false)
      source mapped (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1 chosen
  let baseP (i : Nat) := ((getBaseReward P.state ((getTotalActiveBalance P.state).toOption.getD 0)
    i.toUInt64).toOption.getD 0).toNat
  let previous := (Finset.range P.state.validators.data.size).filter
    (fun i => isActiveAt P.state (getPreviousEpoch P.state) i = true)
  have priced : ∀ s ∈ shares, s.1.toNat ∈ previous ∧ s.2.2.toNat ≤ baseP s.1.toNat := by
    intro s mem
    have read := (facts s mem).2.1
    have active := (reach s mem).1
    have pr := congrArg (saturatingSub · 1) (ej.trans epochZ)
    change getPreviousEpoch J = getPreviousEpoch R.state at pr
    have p := congrArg (saturatingSub · 1) epochP
    change getPreviousEpoch P.state = getPreviousEpoch R.state at p
    have fixedPrev := UInt64.le_trans (getPreviousEpoch_le R.state)
      (getCurrentEpoch_le_activityFixedEpoch _)
    rw [pr] at active
    simp only [isActiveAt, registry] at active
    have oldActive := ((activeKept_of_chainSteps toZ.chainSteps) _ fixedPrev s.1.toNat).symm.trans
      active
    obtain ⟨_, old, _⟩ := isActiveAt_eq_true_iff.mp oldActive
    have inside := (Array.getElem?_eq_some_iff.mp old).1
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (inside.trans_le toP.registryLifecycle.size_le),
      p ▸ ((activeKept_of_chainSteps toP.chainSteps) _ fixedPrev s.1.toNat).trans oldActive⟩, ?_⟩
    dsimp only [baseP]
    rw [Nat.toUInt64_eq, UInt64.ofNat_toNat,
      baseRewardAtJustification toZ toP epochZ epochP ej registry inside total read]
    exact le_rfl
  obtain ⟨A, members, card, budget⟩ := phase0RecipientBudget history toZ epochZ positive credited pc
    off paid shares previous baseP distinct priced blocks fun s mem =>
      ⟨_, by simpa only [getPreviousEpoch, ej] using (reach s mem).2⟩
  refine ⟨W, _, A, members, card, budget, ?_, ?_⟩
  · intro j old tot base inc num den
    have beforeGloas : z.fork < .glamsterdam := Nat.lt_trans early (by decide)
    have within := R.state.registryWithinLimit_of_lt
      ((toZ.fork_eq_of_same_epoch epochZ) ▸ beforeGloas)
    have cast := toNat_toUInt64_of_lt within old
    have price (u b) (read : getTotalActiveBalance J = .ok u)
        (priced : getBaseReward J u j.toUInt64 = .ok b) : b.toNat ≤ base := by
      dsimp only [base, tot]
      rw [baseRewardAtJustification toZ toP epochZ epochP ej registry (v := j.toUInt64)
        (by rwa [cast])
        read priced]
      exact le_rfl
    have listed : getUnslashedAttestingIndices J votes = .ok attesters := by
      rw [getUnslashedAttestingIndices, mapped]; exact among
    have active v (mem : v ∈ attesters) : isActiveAt J (getPreviousEpoch J) v.toNat = true := by
      rw [← named] at mem
      obtain ⟨s, m, rfl⟩ := List.mem_map.mp mem
      exact (reach s m).1
    have bound := phase0Reward early nj ran source listed active inclOk
      (registry ▸ Nat.lt_of_lt_of_le old toZ.registryLifecycle.size_le) price
    have signer := signerShare_le shares distinct j base fun s m eq => by
      have key : s.1 = j.toUInt64 := UInt64.toNat_inj.mp (eq.trans cast.symm)
      exact price t _ total (key ▸ (facts s m).2.1)
    have sum := entries j
    rw [List.sum_map_add] at sum
    have fixedPrev := UInt64.le_trans (getPreviousEpoch_le R.state)
      (getCurrentEpoch_le_activityFixedEpoch _)
    have sumZ := activeSum_eq ((activeKept_of_chainSteps toZ.chainSteps) _ fixedPrev)
      (toZ.effectiveKept_of_same_epoch epochZ) toZ.registryLifecycle.size_le
    have sumP := activeSum_eq ((activeKept_of_chainSteps toP.chainSteps) _ fixedPrev)
      (toP.effectiveKept_of_same_epoch epochP) toP.registryLifecycle.size_le
    have previousJ := congrArg (saturatingSub · 1) (ej.trans epochZ)
    have previousP := congrArg (saturatingSub · 1) epochP
    change getPreviousEpoch J = getPreviousEpoch R.state at previousJ
    change getPreviousEpoch P.state = getPreviousEpoch R.state at previousP
    have totalJ : getTotalActiveBalance J = getTotalActiveBalance z.state := by
      unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
      rw [ej]; simp only [registry]
    have denEq : tot.toNat = activeBalanceTotal J := by
      dsimp only [tot]
      rw [toP.totalActiveBalance_of_same_epoch epochP,
        ← toZ.totalActiveBalance_of_same_epoch epochZ,
        ← totalJ, total]
      exact getTotalActiveBalance_toNat total
    dsimp only [num, den, inc]
    simp only [effectiveAt, isActiveAt, registry, previousJ] at bound
    simp only [effectiveAt, previousP, denEq, sumP, ← sumZ]
    simp only [isActiveAt]
    simp only [actualBalanceAt, balances] at bound ⊢
    have idx (w : ValidatorIndex) : (w = j.toUInt64) ↔ w.toNat = j := by
      rw [← UInt64.toNat_inj, cast]
    simp only [idx]
    apply bound.trans
    let proposer := (shares.map fun s => if s.2.1.proposerIndex.toNat = j then
      s.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat else 0).sum
    change _ = proposer + _ at sum
    rw [sum, Nat.add_assoc _ base proposer, Nat.add_comm proposer]
    exact Nat.add_le_add_left (Nat.add_le_add_right signer _) _
  · intro i v found
    obtain ⟨_, _, below, _, low | ⟨crossed, balance, cap⟩, _⟩ := point i v found
    · exact .inl low
    · exact .inr ⟨crossed.trans_le below, balance.trans below, cap⟩

/-- From Altair there are no delayed inclusion credits; at genesis there are no epoch rewards. -/
private theorem crossingWithoutInclusions {R z z' P : ForkedBeaconState preset}
    (toZ : Run config checks R z) (toP : Run config checks R P)
    (ez : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (ep : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (edge : advanceSlotAcross config checks z = .ok z')
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (fixed : z'.fork = z.fork) (early : z.fork < .pectra)
    (empty : .altair ≤ z.fork ∨ getCurrentEpoch z.state = GENESIS_EPOCH)
    {t : Gwei} (pulled : getTotalActiveBalance P.state = .ok t) :
    ∃ W : BeaconState preset z.fork, (∀ j, j < R.state.validators.data.size →
      let base := ((getBaseReward P.state t j.toUInt64).toOption.getD 0).toNat
      let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      let num := max 1 ((∑ i ∈ (Finset.range P.state.validators.data.size).filter
        (fun i => isActiveAt P.state (getPreviousEpoch P.state) i = true), effectiveAt P i) / inc)
      let den := max 1 (t.toNat / inc)
      actualBalanceAt ⟨z.fork, W⟩ j ≤ actualBalanceAt z j + (if .altair ≤ P.fork then
        base * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum * num /
          (WEIGHT_DENOMINATOR.toNat * den)
        else 3 * (base * max num den / den) + base)) ∧
      (∀ i v, z.state.validators.data[i]? = some v → effectiveAt z' i ≤ effectiveAt z i ∨
        (effectiveAt z i + preset.upwardBand < actualBalanceAt ⟨z.fork, W⟩ i ∧
          effectiveAt z' i ≤ actualBalanceAt ⟨z.fork, W⟩ i ∧
          effectiveAt z' i ≤ preset.MAX_EFFECTIVE_BALANCE.toNat)) := by
  obtain ⟨_, cached, J, scored, W, _, _, _, _, _, _, _, _, _, cache, _, _, just, updated, rewards,
    _, _, _, _, _, _, _, _, registry, balances, phase, point⟩ :=
    preElectraCrossing edge next fixed early
  refine ⟨W, ?_, fun i v read => ?_⟩
  · intro j old base inc num den
    have ej : getCurrentEpoch J = getCurrentEpoch z.state := congrArg (computeEpochAtSlot preset)
      ((processJustificationAndFinalization_slot (EpochStage.action_cases.mp just)).trans
        (frame_processSlot cache).slot)
    have same := (toP.fork_eq_of_same_epoch ep).trans (toZ.fork_eq_of_same_epoch ez).symm
    by_cases az : .altair ≤ z.fork
    · have ap : .altair ≤ P.fork := same ▸ az
      have cast := toNat_toUInt64_of_lt (R.state.registryWithinLimit_of_lt
        ((toZ.fork_eq_of_same_epoch ez) ▸ Nat.lt_trans early (by decide))) old
      have bound := (processRewardsAndPenalties_balance_le_of_inactivityUpdates az
        (J.registryWithinLimit_of_lt (Nat.lt_trans early (by decide)))
        (by simpa only [EpochStage.action, az, ↓reduceDIte] using updated)
        (EpochStage.action_cases.mp rewards) j
        (registry ▸ old.trans_le toZ.registryLifecycle.size_le)
        (base := base) fun u b total read => by
          have atP := baseRewardAtJustification toZ toP ez ep ej registry (v := j.toUInt64)
            (by rwa [cast]) total read
          rw [pulled] at atP
          simp only [Except.toOption, Option.getD_some] at atP
          simp only [base, atP, Except.toOption, Option.getD_some, le_refl]).1
      have agree (e) (fixed : e ≤ activityFixedEpoch R.state) :=
        (activeSum_eq (activeKept_of_chainSteps toP.chainSteps e fixed)
          (toP.effectiveKept_of_same_epoch ep) toP.registryLifecycle.size_le).trans
        (activeSum_eq (activeKept_of_chainSteps toZ.chainSteps e fixed)
          (toZ.effectiveKept_of_same_epoch ez) toZ.registryLifecycle.size_le).symm
      have before := agree _ (UInt64.le_trans (getPreviousEpoch_le R.state)
        (getCurrentEpoch_le_activityFixedEpoch _))
      have now := agree _ (getCurrentEpoch_le_activityFixedEpoch R.state)
      have pj : getPreviousEpoch J = getPreviousEpoch R.state :=
        congrArg (saturatingSub · 1) (ej.trans ez)
      have pp : getPreviousEpoch P.state = getPreviousEpoch R.state :=
        congrArg (saturatingSub · 1) ep
      dsimp only at bound
      simp only [actualBalanceAt, ap, ↓reduceIte, num, den, inc, effectiveAt, pp, ep,
        getTotalActiveBalance_toNat pulled, activeBalanceTotal, before, now]
      simp only [isActiveAt, pj, ej.trans ez, registry, balances] at bound ⊢
      convert bound using 1
      congr 12
    · have genesis := empty.resolve_left az
      rw [(phase (Nat.lt_of_not_le az)).1] at rewards
      have ran : processRewardsAndPenalties config J = .ok W := EpochStage.action_cases.mp rewards
      rw [processRewardsAndPenalties_genesis config (ej.trans genesis), Except.ok.injEq] at ran
      subst W
      simp only [actualBalanceAt, balances]; exact Nat.le_add_right _ _
  · obtain ⟨_, _, below, _, low | ⟨crossed, balance, cap⟩, _⟩ := point i v read
    · exact .inl low
    · exact .inr ⟨crossed.trans_le below, balance.trans below, cap⟩

open ConsolidationQueueRise in
/-- Inside one epoch from Altair, the queue keeps its property. -/
private theorem run_queueFrom {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (altair : .altair ≤ y.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (holds : ∀ {w : ForkedBeaconState preset}, Run config checks x w →
      PendingConsolidationInvariant config w.state) :
    ∀ L, QueueFrom L (getCurrentEpoch x.state) x.state →
      QueueFrom L (getCurrentEpoch x.state) y.state := by
  revert altair
  refine Run.induction_of_same_epoch
    (fun w _ => .altair ≤ w.fork →
      ∀ L, QueueFrom L (getCurrentEpoch x.state) x.state →
        QueueFrom L (getCurrentEpoch x.state) w.state)
    (fun _ _ h => h)
    (fun _ _ _ ok pre prior altair => ?_)
    (fun _ _ lastEq cachedOk _ prior altair => ?_) tail same
  · have step := riseStep_processBlock altair delay (applySignedBlock_ok ok).2.1
    have le := currentEpoch_le_of_chainSteps pre.chainSteps
    intro L start electra
    -- An entry queued before the block keeps its source exit, which the invariant assigns.
    obtain ⟨old, new⟩ := prior altair L start electra
    obtain ⟨grows, added⟩ := step.2.2 electra
    refine ⟨fun c member => grows c (old c member), fun c member => ?_⟩
    rcases added c member with before | ⟨w, read, later, -⟩
    · rcases new c before with listed | ⟨w, read, later⟩
      · exact .inl listed
      · obtain ⟨v, found, -, -, assigned⟩ := (holds pre electra).2 c before
        rw [read, Option.some.injEq] at found
        subst found
        obtain ⟨w', read', kept⟩ := step.2.1.validators _ w read
        exact .inr ⟨w', read', by rw [kept.exitEpoch assigned]; exact later⟩
    · exact .inr ⟨w, read, UInt64.lt_of_le_of_lt le later⟩
  · subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior altair

/-! ### What the epoch keeps up to the update of the effective balances -/

private theorem pendingDeposits_validators {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    (i : ℕ) (inside : i < s.validators.data.size) :
    t.validators.data[i]? = s.validators.data[i]? := by
  rw [Array.getElem?_eq_getElem inside]
  exact processPendingDeposits_getElem? ok i _ (Array.getElem?_eq_getElem inside)

/-- From Electra, the pending deposits run one pass with the churn available. -/
private theorem pendingDeposits_pass {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t) :
    ∃ (churn available : Gwei) (stop : PendingDeposit → Bool)
      (pass : PendingDepositsPass preset f) (read applied moved : List PendingDeposit),
      depositChurnLimit config s = .ok churn ∧
      available.toNat = (s.depositBalanceToConsume electra).toNat + churn.toNat ∧
      PassPendingDepositsFacts config checks stop (getCurrentEpoch s + 1) available s 0 0 #[]
        (s.pendingDeposits electra).data.toList pass read applied moved ∧
      pass.processed ≤ available ∧ t.balances = pass.state.balances := by
  unfold processPendingDeposits at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' (split at ok <;> try cases ok)
  all_goals
    have added := liftAccessor_ok.mp
      ‹liftAccessor (liftArith (addChecked (getCurrentEpoch s) 1)) = .ok _›
    rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added
    obtain rfl := UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
    have avail := liftAccessor_ok.mp
      ‹liftAccessor (liftArith (addChecked (s.depositBalanceToConsume electra) _)) = .ok _›
    rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at avail
    have churned := liftAccessor_ok.mp ‹liftAccessor (depositChurnLimit config s) = .ok _›
    have passed := ‹passPendingDeposits config checks _ _ _ s 0 0 #[] _ = .ok _›
    obtain ⟨read, applied, moved, facts⟩ := passPendingDeposits_applied passed
    exact ⟨_, _, _, _, read, applied, moved, churned, avail.2, facts,
      passPendingDeposits_processed_le passed UInt64.zero_le, rfl⟩

/-- The status that the pending deposits read of a key is that of its first validator. -/
private theorem depositTargetStatus_of_found {f : Fork} {s : BeaconState preset f} {next : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {i : ℕ} {status : Bool × Bool}
    (found : s.validators.data.findIdx? (·.pubkey == pubkey) = some i)
    (ok : depositTargetStatus s next pubkey = .ok status) :
    ∃ v, s.validators.data[i]? = some v ∧
      status = (decide (v.exitEpoch < FAR_FUTURE_EPOCH), decide (v.withdrawableEpoch < next)) := by
  unfold depositTargetStatus at ok
  rw [found] at ok
  simp only [bind, Except.bind, liftArith, Except.mapError] at ok
  split at ok
  · cases ok
  rename_i index converted
  have conv : ofNatChecked i = .ok index := by
    split at converted
    · cases converted
    · rename_i v h
      cases converted
      exact h
  obtain ⟨_, same⟩ := ofNatChecked_ok_iff.mp conv
  split at ok
  · cases ok
  · rename_i v read
    cases ok
    exact ⟨v, same ▸ getValidator_eq_ok_iff.mp read, rfl⟩

/-- Applied deposits credit an old position only with deposits whose key first sits there. -/
private theorem appliedDeposits_balances {f : Fork} {s : BeaconState preset f} :
    ∀ (A : List PendingDeposit) (u w : BeaconState preset f), BalancesMatch u →
      s.validators.data.size ≤ u.validators.data.size →
      (∀ j < s.validators.data.size, u.validators.data[j]? = s.validators.data[j]?) →
      A.foldlM (applyPendingDeposit config checks) u = .ok w →
      ∀ i < s.validators.data.size, actualBalanceAt ⟨f, w⟩ i ≤ actualBalanceAt ⟨f, u⟩ i +
        pendingAmount (A.filter fun d =>
          s.validators.data.findIdx? (·.pubkey == d.pubkey) == some i)
  | [], u, w, _, _, _, ok, i, _ => by
    cases ok
    simp [pendingAmount]
  | d :: rest, u, w, matched, grows, same, ok, i, inside => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨u1, step, ok⟩ := ok
    have matched1 := (applyPendingDeposit_kept step).1 matched
    have one : (s.validators.data.size ≤ u1.validators.data.size ∧
        ∀ j < s.validators.data.size, u1.validators.data[j]? = s.validators.data[j]?) ∧
        actualBalanceAt ⟨f, u1⟩ i ≤ actualBalanceAt ⟨f, u⟩ i +
          (if (s.validators.data.findIdx? (·.pubkey == d.pubkey) == some i) = true then
            d.amount.toNat else 0) := by
      cases known : u.validators.data.findIdx? (·.pubkey == d.pubkey) with
      | some k =>
        obtain ⟨⟨balance, raised, before, after, value⟩, others⟩ :=
          applyPendingDeposit_known_balances known step
        have validators : u1.validators = u.validators := by
          simp only [applyPendingDeposit, known, liftAccessor_ok, bind_ok_iff] at step
          obtain ⟨_, _, raised⟩ := step
          exact increaseBalance_validators raised
        refine ⟨⟨by rw [validators]; exact grows, fun j lt => by rw [validators]; exact same j lt⟩,
          ?_⟩
        by_cases here : k = i
        · subst here
          have first := Array.findIdx?_of_prefix inside same known
          simp only [first, beq_self_eq_true, ↓reduceIte]
          simp [actualBalanceAt, before, after, value]
        · have kept : actualBalanceAt ⟨f, u1⟩ i = actualBalanceAt ⟨f, u⟩ i := by
            simp [actualBalanceAt, others i (Ne.symm here)]
          omega
      | none =>
        unfold applyPendingDeposit at step
        split at step
        · split at step
          · cases step
            exact ⟨⟨grows, same⟩, Nat.le_add_right _ _⟩
          simp only [bind_ok_iff] at step
          obtain ⟨_, _, step⟩ := step
          split at step
          · obtain ⟨validators, balances⟩ := addValidatorToRegistry_push step matched
            have small : i < u.balances.data.size := by
              have := matched; unfold BalancesMatch at this; omega
            refine ⟨⟨by rw [validators, Array.size_push]; omega, fun j lt => ?_⟩, ?_⟩
            · rw [validators, Array.getElem?_push]
              split
              · omega
              · exact same j lt
            · simp only [actualBalanceAt, balances, Array.getElem?_push, Nat.ne_of_lt small,
                ↓reduceIte]
              exact Nat.le_add_right _ _
          · cases step
            exact ⟨⟨grows, same⟩, Nat.le_add_right _ _⟩
        · rename_i position found
          rw [known] at found
          cases found
    have later := appliedDeposits_balances rest u1 w matched1 one.1.1 one.1.2 ok i inside
    have two := one.2
    simp only [List.filter_cons]
    split
    · rename_i hit
      simp only [hit, ↓reduceIte] at two
      simp only [pendingAmount, List.map_cons, List.sum_cons] at later ⊢
      omega
    · rename_i miss
      simp only [miss, Bool.false_eq_true, ↓reduceIte] at two
      omega

/-- Pending amounts grow with the filter. -/
private theorem pendingAmount_filter_le (l : List PendingDeposit) {p q : PendingDeposit → Bool}
    (le : ∀ d ∈ l, p d = true → q d = true) :
    pendingAmount (l.filter p) ≤ pendingAmount (l.filter q) := by
  -- The deposits that pass `p` are those of the `q` deposits that pass `p`.
  have kept : l.filter p = (l.filter q).filter p := by
    rw [List.filter_filter]
    exact List.filter_congr fun d member => by cases hp : p d <;> simp [hp, le d member]
  unfold pendingAmount
  rw [kept]
  exact Base.sum_map_filter_le

/-- From Electra, the pending deposits credit at most the limit of validators per epoch.

They credit the validators that do not withdraw at most the churn available. -/
private theorem rise_pendingDeposits {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    (matched : BalancesMatch s) :
    ∃ (credit : ℕ → ℕ) (keys : Finset ℕ),
      keys.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧ (∀ i ∉ keys, credit i = 0) ∧
      (∀ i < s.validators.data.size,
        actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i + credit i) ∧
      ∀ (U : Finset ℕ) (churn : Gwei), depositChurnLimit config s = .ok churn →
        (∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) →
        ∑ i ∈ U, credit i ≤ (s.depositBalanceToConsume electra).toNat + churn.toNat := by
  obtain ⟨churn, available, stop, pass, read, applied, moved, churned, avail, facts, within,
    balances⟩ := pendingDeposits_pass ok
  let tgt (d : PendingDeposit) := s.validators.data.findIdx? (·.pubkey == d.pubkey)
  refine ⟨fun i => pendingAmount (applied.filter fun d => tgt d == some i),
    (applied.filterMap tgt).toFinset, ?_, ?_, ?_, ?_⟩
  · refine (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans
      (facts.appliedSublist.length_le.trans ?_))
    have := facts.bounded
    omega
  · intro i absent
    show pendingAmount _ = 0
    have empty : (applied.filter fun d => tgt d == some i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro d member hit
      apply absent
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨d, member, by simpa using hit⟩
    rw [empty]
    rfl
  · intro i inside
    have bound := appliedDeposits_balances applied s pass.state matched (Nat.le_refl _)
      (fun _ _ => rfl) facts.applies i inside
    simpa only [actualBalanceAt, balances] using bound
  · intro U churn' churnedOk hU
    rw [churnedOk] at churned
    cases churned
    -- The credits to the validators of `U` come from the deposits whose key first sits in `U`.
    let inU (d : PendingDeposit) : Bool := match tgt d with
      | some i => decide (i ∈ U)
      | none => false
    have split (A : List PendingDeposit) :
        ∑ i ∈ U, pendingAmount (A.filter fun d => tgt d == some i) =
          pendingAmount (A.filter inU) := by
      induction A with
      | nil => simp [pendingAmount]
      | cons d rest ih =>
        have each : ∀ i, pendingAmount ((d :: rest).filter fun d => tgt d == some i) =
            (if tgt d = some i then d.amount.toNat else 0) +
              pendingAmount (rest.filter fun d => tgt d == some i) := by
          intro i
          simp only [List.filter_cons]
          split
          · rename_i hit
            simp only [beq_iff_eq] at hit
            simp [hit, pendingAmount]
          · rename_i miss
            simp only [beq_iff_eq] at miss
            simp [miss]
        rw [Finset.sum_congr rfl (fun i _ => each i), Finset.sum_add_distrib, ih]
        simp only [List.filter_cons]
        cases hd : tgt d with
        | none => simp [inU, hd]
        | some j =>
          simp only [Option.some.injEq, Finset.sum_ite_eq, inU, hd]
          by_cases member : j ∈ U
          · simp [member, pendingAmount]
          · simp [member]
    show ∑ i ∈ U, pendingAmount (applied.filter fun d => tgt d == some i) ≤ _
    rw [split, facts.appliedFilter, List.filter_filter]
    have le := pendingAmount_filter_le read (q := fun deposit =>
        (depositTargetStatus s (getCurrentEpoch s + 1) deposit.pubkey).toOption ==
          some (false, false))
      (p := fun d => inU d && ((depositTargetStatus s (getCurrentEpoch s + 1) d.pubkey).toOption !=
          some (true, false))) (by
        intro d member both
        simp only [Bool.and_eq_true] at both
        obtain ⟨inside, applies⟩ := both
        obtain ⟨status, statusOk⟩ := facts.statusOk d member
        cases hd : tgt d with
        | none => simp [inU, hd] at inside
        | some j =>
          simp only [inU, hd, decide_eq_true_eq] at inside
          obtain ⟨v, read, rfl⟩ := depositTargetStatus_of_found hd statusOk
          obtain ⟨v', read', notWithdrawn⟩ := hU j inside
          rw [read, Option.some.injEq] at read'
          subst v'
          simp only [statusOk, Except.toOption, bne_iff_ne, ne_eq] at applies
          simp only [statusOk, Except.toOption, beq_iff_eq]
          simp only [notWithdrawn, decide_false] at applies ⊢
          cases h : decide (v.exitEpoch < FAR_FUTURE_EPOCH)
          · rfl
          · rw [h] at applies
            exact absurd rfl applies)
    have used := facts.used
    have availLe := UInt64.le_iff_toNat_le.mp within
    simp only [UInt64.toNat_zero, Nat.zero_add] at used
    omega

/-- A consolidation moves at most the effective balance of a due source that is not slashed. -/
private def consolidationGain {f : Fork} (s : BeaconState preset f) (next : Epoch)
    (c : PendingConsolidation) : ℕ :=
  match s.validators.data[c.sourceIndex.toNat]? with
  | some w => if w.slashed = false ∧ w.withdrawableEpoch ≤ next then w.effectiveBalance.toNat
    else 0
  | none => 0

/-- A pass of the consolidations keeps the registry and credits each target at most its gains. -/
private theorem passConsolidations_gain {f : Fork} {next : Epoch} :
    ∀ {list : List PendingConsolidation} {s : BeaconState preset f} {result},
      passPendingConsolidations next s list = .ok result →
      result.1.validators = s.validators ∧
      ∀ i, actualBalanceAt ⟨f, result.1⟩ i ≤ actualBalanceAt ⟨f, s⟩ i +
        (list.map fun c => if c.targetIndex.toNat = i then consolidationGain s next c else 0).sum
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, fun _ => Nat.le_add_right _ _⟩
  | consolidation :: rest, s, result, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source sourceOk
    have sourceRead := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp sourceOk)
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      obtain ⟨same, bound⟩ := passConsolidations_gain recur
      refine ⟨same, fun i => (bound i).trans ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega
    split at computed
    · cases computed
      exact ⟨rfl, fun _ => Nat.le_add_right _ _⟩
    rename_i notSlashed waiting
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i loweredState loweredOk
    split at computed
    · cases computed
    rename_i raisedState raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    have lowered := liftAccessor_ok.mp loweredOk
    have raised := liftAccessor_ok.mp raisedOk
    have validators : raisedState.validators = s.validators :=
      (increaseBalance_validators raised).trans (decreaseBalance_validators lowered)
    obtain ⟨same, bound⟩ := passConsolidations_gain recur
    have gains : ∀ c, consolidationGain raisedState next c = consolidationGain s next c := by
      intro c
      simp only [consolidationGain, validators]
    simp only [gains] at bound
    refine ⟨same.trans validators, fun i => ?_⟩
    have down := actualBalanceAt_decreaseBalance lowered i
    have up := actualBalanceAt_increaseBalance raised i
    have head : (if consolidation.targetIndex.toNat = i then
        consolidationGain s next consolidation else 0) =
        if consolidation.targetIndex.toNat = i then source.effectiveBalance.toNat else 0 := by
      have clear : source.slashed = false := by simpa using notSlashed
      have due : source.withdrawableEpoch ≤ next := UInt64.not_lt.mp waiting
      simp [consolidationGain, sourceRead, clear, due]
    have moved := UInt64.toNat_min ‹Gwei› source.effectiveBalance
    have movedLe : (min ‹Gwei› source.effectiveBalance).toNat ≤ source.effectiveBalance.toNat := by
      rw [moved]; exact Nat.min_le_right _ _
    have later := bound i
    simp only [List.map_cons, List.sum_cons, head]
    split at up <;> split <;> omega

/-- The slashings of an epoch never raise a balance. -/
private theorem slashings_lower {f : Fork} {s t : BeaconState preset f}
    (ok : processSlashings s = .ok t) (i : ℕ) :
    actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i := by
  rcases later : t.balances.data[i]? with _ | balance
  · simp [actualBalanceAt, later]
  · obtain ⟨earlier, found, le⟩ := balanceNotRaised_processSlashings ok i balance later
    simpa [actualBalanceAt, later, found] using UInt64.le_iff_toNat_le.mp le

/-! ### The end of an epoch -/

/-- The update of one effective balance changes only the validator at its position.

It keeps the other fields of that validator and every balance. -/
private theorem updateEffectiveBalance_read {f : Fork} {s t : BeaconState preset f} {j : ℕ}
    (ok : updateEffectiveBalance s j = .ok t) :
    t.balances = s.balances ∧ ∃ validator balance next,
      s.validators.data[j]? = some validator ∧ s.balances.data[j]? = some balance ∧
      updatedEffectiveBalance preset (withdrawalMaxEffectiveBalance preset f validator) balance
        validator.effectiveBalance = .ok next ∧
      ∀ i, t.validators.data[i]? =
        if i = j then some { validator with effectiveBalance := next }
        else s.validators.data[i]? := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, balance, read, next, updated, set⟩ := ok
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, validator, balance, next, getValidatorAt_eq_ok_iff.mp found,
    getBalanceAt_eq_ok_iff.mp read, updated, fun i => ?_⟩
  by_cases same : i = j
  · subst i
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  · simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm same, same]

/-- A validator with only its effective balance cleared, to compare the other fields. -/
private def withoutEffective (v : Validator) : Validator := { v with effectiveBalance := 0 }

/-- The update of the effective balances keeps every other field of each validator. -/
private theorem effectiveUpdates_others {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : ℕ) :
    (t.validators.data[i]?).map withoutEffective =
      (s.validators.data[i]?).map withoutEffective := by
  refine processEffectiveBalanceUpdates_induction
    (fun w : BeaconState preset f =>
      (w.validators.data[i]?).map withoutEffective = (s.validators.data[i]?).map withoutEffective)
    (fun a j b prior step => ?_) rfl ok
  obtain ⟨-, validator, -, next, found, -, -, reads⟩ := updateEffectiveBalance_read step
  rw [reads i]
  split
  · rename_i here
    subst here
    rw [← prior, found]
    rfl
  · exact prior

/-- The pending balances keep every existing validator. -/
private theorem pendingBalances_validators {f : Fork} {s t : BeaconState preset f}
    (ok : processPendingBalances config checks s = .ok t) (i : ℕ)
    (inside : i < s.validators.data.size) :
    t.validators.data[i]? = s.validators.data[i]? := by
  unfold processPendingBalances at ok
  split at ok
  · obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp ok
    rw [(processPendingConsolidations_kept consolidatedOk).1]
    exact pendingDeposits_validators depositedOk i inside
  · cases ok; rfl

/-- A trace that starts with a stage runs that stage, then the rest. -/
private theorem trace_cons {σ ε : Type} {action : EpochStage → σ → Except ε σ} {k : EpochStage}
    {ks : List EpochStage} {s t : σ} (trace : EpochTrace action (k :: ks) s t) :
    ∃ u, action k s = .ok u ∧ EpochTrace action ks u t := by
  cases trace with
  | cons first rest => exact ⟨_, first, rest⟩

/-- An empty trace ends where it starts. -/
private theorem trace_nil {σ ε : Type} {action : EpochStage → σ → Except ε σ} {s t : σ}
    (trace : EpochTrace action [] s t) : s = t := by
  cases trace
  rfl

/-- Two registries that agree on a position, up to its effective balance, agree on its activity. -/
private theorem isActiveAt_eq_of_others {f g : Fork} {a : BeaconState preset f}
    {b : BeaconState preset g} {i : ℕ} (epoch : Epoch)
    (same : (b.validators.data[i]?).map withoutEffective =
      (a.validators.data[i]?).map withoutEffective) :
    isActiveAt b epoch i = isActiveAt a epoch i := by
  unfold isActiveAt
  cases hb : b.validators.data[i]? <;> cases ha : a.validators.data[i]? <;>
    simp only [hb, ha, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at same ⊢
  rename_i w v
  have activation := congrArg Validator.activationEpoch same
  have exit := congrArg Validator.exitEpoch same
  simp only [withoutEffective] at activation exit
  simp only [Option.getD_some, isActiveValidator, activation, exit]

/-- From Electra, the steps of an epoch transition up to the pending balances.

Up to the pending balances the steps keep the slot, the queue, the churn left and activity.

They also keep effective balances, credentials, slashes and assigned exits. -/
private theorem rise_epoch {f : Fork} {c t : BeaconState preset f} (altair : .altair ≤ f)
    (electra : .pectra ≤ f) (ok : processEpoch config checks c = .ok t) :
    ∃ justified scored rewarded reset before after : BeaconState preset f,
      processJustificationAndFinalization c = .ok justified ∧
      processInactivityUpdates config justified altair = .ok scored ∧
      -- The rewards read the state after the inactivity update, which follows justification.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- The registry updates, the slashings and the reset after the rewards only lower balances.
      (∀ i, actualBalanceAt ⟨f, reset⟩ i ≤ actualBalanceAt ⟨f, rewarded⟩ i) ∧
      processPendingBalances config checks reset = .ok before ∧
      -- The pending balances lead to the effective-balance update.
      --
      -- From Gloas, the builder payments also lead to it.
      --
      -- That update gives the registry.
      (∃ paid, EpochStage.Edge config checks .payments before paid ∧
        processEffectiveBalanceUpdates paid = .ok after) ∧ t.validators = after.validators ∧
      reset.slot = c.slot ∧ c.validators.data.size ≤ reset.validators.data.size ∧
      (∀ epoch ≤ activityFixedEpoch c, ∀ i, isActiveAt reset epoch i = isActiveAt c epoch i) ∧
      EffectiveKept c reset ∧ RegistryLifecycle c reset ∧ WithdrawableKept c reset ∧
      (∀ (i : ℕ) (v w : Validator), c.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true) ∧
      (∀ (i : ℕ) (v : Validator), c.validators.data[i]? = some v → ∃ w,
        reset.validators.data[i]? = some w ∧
          w.withdrawalCredentials = v.withdrawalCredentials) ∧
      (ExitsOrdered c → ExitsOrdered reset) ∧ (BalancesMatch c → BalancesMatch reset) ∧
      (PendingConsolidationInvariant config c → PendingConsolidationInvariant config reset) ∧
      reset.pendingConsolidations = c.pendingConsolidations ∧
      reset.depositBalanceToConsume = c.depositBalanceToConsume := by
  have trace := processEpoch_trace ok
  change EpochTrace _ ([.justification, .inactivity, .rewards, .registry, .slashings,
    .eth1Reset] ++ ([.pendingDeposits, .pendingConsolidations] ++ ([.payments,
      .effectiveBalances] ++ [.slashingsReset, .randaoReset, .history, .participation,
        .syncCommittees, .proposerLookahead, .ptcWindow]))) _ _ at trace
  obtain ⟨reset, head, rest⟩ := EpochTrace.append_iff.mp trace
  obtain ⟨before, pending, rest⟩ := EpochTrace.append_iff.mp rest
  obtain ⟨after, updates, rest⟩ := EpochTrace.append_iff.mp rest
  obtain ⟨justified, jA, head⟩ := trace_cons head
  obtain ⟨scored, sA, head⟩ := trace_cons head
  obtain ⟨rewarded, rA, head⟩ := trace_cons head
  obtain ⟨registered, gA, head⟩ := trace_cons head
  obtain ⟨slashed, lA, head⟩ := trace_cons head
  obtain ⟨reset', eA, head⟩ := trace_cons head
  cases trace_nil head
  obtain ⟨deposited, dA, pending⟩ := trace_cons pending
  obtain ⟨before', cA, pending⟩ := trace_cons pending
  cases trace_nil pending
  obtain ⟨paid, pA, updates⟩ := trace_cons updates
  obtain ⟨after', uA, updates⟩ := trace_cons updates
  cases trace_nil updates
  have jE := EpochStage.action_cases.mp jA
  have sE := EpochStage.action_cases.mp sA
  have rE := EpochStage.action_cases.mp rA
  have gE := EpochStage.action_cases.mp gA
  have lE := EpochStage.action_cases.mp lA
  have eE := EpochStage.action_cases.mp eA
  have dE := EpochStage.action_cases.mp dA
  have cE := EpochStage.action_cases.mp cA
  have pE := EpochStage.action_cases.mp pA
  have uE := EpochStage.action_cases.mp uA
  have jOk : processJustificationAndFinalization c = .ok justified := jE
  have sOk : processInactivityUpdates config justified altair = .ok scored := by
    simpa only [EpochStage.Edge, altair, ↓reduceDIte] using sE
  have rOk : processRewardsAndPenalties config scored = .ok rewarded := rE
  have gOk : processRegistryUpdates config rewarded = .ok registered := gE
  have lOk : processSlashings registered = .ok slashed := lE
  have uOk : processEffectiveBalanceUpdates paid = .ok after := uE
  have paidV : paid.validators = before.validators := pE.validators_eq ⟨nofun, nofun, nofun⟩
  -- The steps after the update keep the registry.
  have last : t.validators = after.validators :=
    EpochTrace.transport (fun a b : BeaconState preset f => b.validators = a.validators)
      (fun _ => rfl) (fun {_ _ _} one two => two.trans one) (fun k member a b computed =>
        (EpochStage.action_cases.mp computed).validators_eq (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨nofun, nofun, nofun⟩)) rest
  -- The pending balances.
  have pendingOk : processPendingBalances config checks reset = .ok before := by
    unfold processPendingBalances
    by_cases electra : .pectra ≤ f
    · simp only [electra, ↓reduceDIte]
      have dOk : processPendingDeposits config checks reset electra = .ok deposited := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
      have cOk : processPendingConsolidations deposited electra = .ok before := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
      exact bind_ok_iff.mpr ⟨_, dOk, cOk⟩
    · simp only [electra, ↓reduceDIte]
      have one : reset = deposited := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
      have two : deposited = before := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
      rw [one, two]
      rfl
  -- What each step before the pending balances keeps.
  have jRec := jE.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have sRec := sE.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have eRec := eE.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have rSame := rE.validators_eq ⟨nofun, nofun, nofun⟩
  have lSame := lE.validators_eq ⟨nofun, nofun, nofun⟩
  have laws := mutatorEpochFrameLaws.toEpochStepLaws (preset := preset) (fork := f)
  have frame : MutatorFrame justified reset :=
    (laws.epochEdge (stage := .inactivity) ⟨nofun, nofun, nofun, nofun⟩ sA).trans <|
    (laws.epochEdge (stage := .rewards) ⟨nofun, nofun, nofun, nofun⟩ rA).trans <|
    (laws.epochEdge (stage := .registry) ⟨nofun, nofun, nofun, nofun⟩ gA).trans <|
    (laws.epochEdge (stage := .slashings) ⟨nofun, nofun, nofun, nofun⟩ lA).trans
      (laws.epochEdge (stage := .eth1Reset) ⟨nofun, nofun, nofun, nofun⟩ eA)
  have growsG : rewarded.validators.data.size ≤ registered.validators.data.size :=
    (frame_processRegistryUpdates gOk).registryGrows
  have sizeR : registered.validators.data.size = reset.validators.data.size := by
    rw [eRec.1, lSame]
  have rewardedV : rewarded.validators = c.validators := by
    rw [rSame, sRec.1, jRec.1]
  have growsReset : c.validators.data.size ≤ reset.validators.data.size := by
    rw [← sizeR, ← rewardedV]; exact growsG
  have keptReset : EffectiveKept c reset :=
    effectiveKept_trans (effectiveKept_data (by rw [rewardedV]))
      (effectiveKept_trans (effectiveKept_registry gOk)
        (effectiveKept_data (by rw [eRec.1, lSame])) growsG) (by rw [rewardedV])
  have lifeReset : RegistryLifecycle c reset :=
    (RegistryLifecycle.of_data (by rw [rewardedV])).trans
      ((registryLifecycle_processRegistryUpdates gOk).trans
        (RegistryLifecycle.of_data (by rw [eRec.1, lSame])))
  -- A's registry lemma, read across the steps around it, which keep the registry.
  have wdReset : WithdrawableKept c reset := fun i v w found read =>
    withdrawableKept_processRegistryUpdates electra gOk i v w (by rw [rewardedV]; exact found)
      (by rw [eRec.1, lSame] at read; exact read)
  have slashedReset : ∀ (i : ℕ) (v w : Validator), c.validators.data[i]? = some v →
      reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true :=
    fun i v w found read flag => frame.slashed i v w (by rw [jRec.1]; exact found) read flag
  -- The registry frame keeps the credentials; the other steps keep the registry.
  have credReset : ∀ (i : ℕ) (v : Validator), c.validators.data[i]? = some v → ∃ w,
      reset.validators.data[i]? = some w ∧ w.withdrawalCredentials = v.withdrawalCredentials := by
    intro i v found
    obtain ⟨w, read, same⟩ :=
      (processRegistryUpdates_kept gOk).1 i v (by rw [rewardedV]; exact found)
    exact ⟨w, by rw [eRec.1, lSame]; exact read, same.2.2.1⟩
  -- Activity at the reset reads the registry after the epoch, which keeps it.
  have activeReset : ∀ epoch ≤ activityFixedEpoch c, ∀ i,
      isActiveAt reset epoch i = isActiveAt c epoch i := by
    intro epoch le i
    by_cases inside : i < reset.validators.data.size
    · have others : (t.validators.data[i]?).map withoutEffective =
          (reset.validators.data[i]?).map withoutEffective := by
        rw [last, effectiveUpdates_others uOk i, paidV]
        by_cases electra : .pectra ≤ f
        · have dOk : processPendingDeposits config checks reset electra = .ok deposited := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
          have cOk : processPendingConsolidations deposited electra = .ok before := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
          rw [(processPendingConsolidations_kept cOk).1, pendingDeposits_validators dOk i inside]
        · have one : reset = deposited := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
          have two : deposited = before := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
          rw [one, two]
      rw [← isActiveAt_eq_of_others epoch others]
      exact activeKept_processEpoch ok epoch le i
    · have absent : reset.validators.data[i]? = Option.none := Array.getElem?_eq_none (by omega)
      have absent' : c.validators.data[i]? = Option.none := Array.getElem?_eq_none (by omega)
      simp only [isActiveAt, absent, absent', Option.map_none]
  refine ⟨justified, scored, rewarded, reset, before, after, jOk, sOk, rOk, fun i => ?_,
    pendingOk, ⟨paid, pE, uOk⟩, last, ?_, growsReset, activeReset, keptReset, lifeReset, wdReset,
    slashedReset,
    credReset, fun h => ?_,
    fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have one : actualBalanceAt ⟨f, reset⟩ i = actualBalanceAt ⟨f, slashed⟩ i := by
      simp only [actualBalanceAt, eRec.2.1]
    have two := slashings_lower lOk i
    have three : actualBalanceAt ⟨f, registered⟩ i = actualBalanceAt ⟨f, rewarded⟩ i := by
      simp only [actualBalanceAt, processRegistryUpdates_balances gOk]
    omega
  · rw [frame.slot, jRec.2.2.2.2]
  · apply frame.exitsOrdered
    unfold ExitsOrdered at h ⊢
    rw [jRec.1]
    exact h
  · apply frame.balancesMatch
    unfold BalancesMatch at h ⊢
    rw [jRec.1, jRec.2.1]
    exact h
  · exact eE.pendingConsolidationInvariant <| lE.pendingConsolidationInvariant <|
      gE.pendingConsolidationInvariant <| rE.pendingConsolidationInvariant <|
      sE.pendingConsolidationInvariant <| jE.pendingConsolidationInvariant h
  · rw [eE.samePendingQueue nofun, lE.samePendingQueue nofun, gE.samePendingQueue nofun,
      rE.samePendingQueue nofun, sE.samePendingQueue nofun, jE.samePendingQueue nofun]
  · rw [eE.depositCarry nofun, lE.depositCarry nofun, gE.depositCarry nofun,
      rE.depositCarry nofun, sE.depositCarry nofun, jE.depositCarry nofun]

/-- From Electra, the slot that ends an epoch, read from its last state. -/
private theorem rise_edge {z z' : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok z')
    (altair : .altair ≤ z.fork) (electra : .pectra ≤ z.fork)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1) :
    ∃ cached justified scored rewarded reset before : BeaconState preset z.fork,
      processSlot z.state = .ok cached ∧
      processJustificationAndFinalization cached = .ok justified ∧
      processInactivityUpdates config justified altair = .ok scored ∧
      -- The rewards read the state after the inactivity update, which follows justification.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- The steps after them up to the pending balances only lower balances, and keep the reads.
      (∀ i, actualBalanceAt ⟨z.fork, reset⟩ i ≤ actualBalanceAt ⟨z.fork, rewarded⟩ i) ∧
      processPendingBalances config checks reset = .ok before ∧
      reset.slot = z.state.slot ∧ z.state.validators.data.size ≤ reset.validators.data.size ∧
      (∀ epoch ≤ activityFixedEpoch z.state, ∀ i,
        isActiveAt reset epoch i = isActiveAt z.state epoch i) ∧
      EffectiveKept z.state reset ∧ RegistryLifecycle z.state reset ∧
      WithdrawableKept z.state reset ∧
      (∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true) ∧
      (ExitsOrdered z.state → ExitsOrdered reset) ∧
      (BalancesMatch z.state → BalancesMatch reset) ∧
      (PendingConsolidationInvariant config z.state →
        PendingConsolidationInvariant config reset) ∧
      reset.pendingConsolidations = z.state.pendingConsolidations ∧
      reset.depositBalanceToConsume = z.state.depositBalanceToConsume ∧
      -- An effective balance after the slot rises only past the upward band.
      --
      -- It rises to at most the balance after the pending balances and the largest value before.
      ∀ (i : ℕ) (v : Validator), z.state.validators.data[i]? = some v →
        effectiveAt z' i ≤ v.effectiveBalance.toNat ∨
          (v.effectiveBalance.toNat + preset.upwardBand < actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i ≤ actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i ≤ (withdrawalMaxEffectiveBalance preset z.fork v).toNat) := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain ⟨nextSlot, cached, epoched, sum, cachedOk, epochedOk, rfl⟩ := advanceSlot_ok advancedOk
  have slotAfter : z'.state.slot = nextSlot := processUpgrades_slot upgraded
  have cachedOk' := cachedOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  unfold epochIfLast at epochedOk
  split at epochedOk
  swap
  · rename_i inside
    have same := nextSlot_epoch_of_inside sum inside
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slotAfter] at next
    omega
  obtain ⟨justified, scored, rewarded, reset, before, after, justifiedOk, scoredOk, rewardedOk,
    lower, pendingOk, ⟨paid, paidEdge, updated⟩, validators, slot, size, active, kept, life, wd,
    persist, cred, exits, matched, holds, queue, carry⟩ := rise_epoch altair electra epochedOk
  subst cachedEq
  refine ⟨_, justified, scored, rewarded, reset, before, cachedOk', justifiedOk, scoredOk,
    rewardedOk, lower, pendingOk, slot, size, active, kept,
    RegistryLifecycle.trans (RegistryLifecycle.of_data (by rfl)) life,
    fun i v w found read => wd i v w found read,
    persist, exits,
    matched, holds, queue,
    carry, fun i v found => ?_⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨w, read, sameKeys⟩ := cred i v found
  have insideReset := (Array.getElem?_eq_some_iff.mp read).1
  have readPaid : paid.validators.data[i]? = some w := by
    rw [paidEdge.validators_eq ⟨nofun, nofun, nofun⟩,
      pendingBalances_validators pendingOk i insideReset]
    exact read
  have paidBalance : actualBalanceAt ⟨z.fork, paid⟩ i = actualBalanceAt ⟨z.fork, before⟩ i := by
    simp only [actualBalanceAt,
      paidEdge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩]
  have effective : w.effectiveBalance.toNat = v.effectiveBalance.toNat := by
    have one := kept i inside
    simp only [effectiveAt, read, found, Option.map_some, Option.getD_some] at one
    exact one
  have upgradedLe := balanceDrift_upgrades_upper upgraded i
  have endSame : effectiveAt ⟨z.fork, { epoched with slot := nextSlot }⟩ i =
      effectiveAt ⟨z.fork, after⟩ i := by
    simp only [effectiveAt, validators]
  have capSame : withdrawalMaxEffectiveBalance preset z.fork w =
      withdrawalMaxEffectiveBalance preset z.fork v := by
    unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance hasCompoundingWithdrawalCredential
    rw [sameKeys]
  rw [← effective, ← capSame]
  rcases processEffectiveBalanceUpdates_rise updated readPaid with
    low | ⟨crossed, belowBalance, belowCap⟩
  · exact .inl (by omega)
  · rw [paidBalance] at crossed belowBalance
    exact .inr ⟨crossed, by omega, by omega⟩

/-! ### The rise of one validator, in natural numbers -/

/-- The rise of one effective balance over the end of an epoch, from bounds on its balance.

Off the debited validators it is at most its crossing, plus the band and transfers if any.

On them it is at most the upward band, its credit and its transfers. -/
private theorem rise_one {EB effY band bal aZ aR aP flag extra blocksSync slotsSync pc dep
      slashBack nSync capR capZ capP minAct : ℕ}
    (update : effY ≤ EB ∨ (EB + band < bal ∧ effY ≤ bal ∧ effY ≤ capZ))
    (balance : bal ≤ aZ + flag + extra)
    (branch : aZ ≤ aR + blocksSync + pc + dep) (blocks : blocksSync ≤ slotsSync)
    (converted : capZ ≠ capR → aZ ≤ minAct + blocksSync + pc + dep)
    (activation : capR ≤ EB → capZ ≠ capR → minAct ≤ EB) :
    ((aR ≤ aP + slashBack + nSync → capR = capP →
      effY - EB ≤ (if EB < capP then
          (if EB + band < aP + slashBack + nSync + (flag + slotsSync) then
            aP + slashBack + nSync + (flag + slotsSync) - EB else 0)
        else (if band < flag + slotsSync then flag + slotsSync else 0)) +
        (if pc + extra + dep = 0 then 0 else band) + (pc + extra) + dep) ∧
    ((EB < capR → aR ≤ EB + band) →
      effY - EB ≤ band + (flag + slotsSync) + (pc + extra) + dep)) := by
  constructor
  · intro nondebited caps
    rcases update with low | ⟨crossed, belowBalance, belowCap⟩
    · have : effY - EB = 0 := by omega
      omega
    by_cases below : EB < capP
    · simp only [below, ↓reduceIte]
      split <;> split <;> omega
    · simp only [below, ↓reduceIte]
      by_cases same : capZ = capR
      · omega
      · have conv := converted same
        have act := activation (by omega) same
        split <;> split <;> omega
  · intro debited
    rcases update with low | ⟨crossed, belowBalance, belowCap⟩
    · omega
    by_cases below : EB < capR
    · have := debited below
      omega
    · by_cases same : capZ = capR
      · omega
      · have conv := converted same
        have act := activation (by omega) same
        omega

/-- The rises add up to the crossings, bands, largest credits, transfers and deposit caps. -/
private theorem rise_sum {U A D B : Finset ℕ} {rise crossing transfer : ℕ → ℕ}
    {band creditMax capMax : ℕ}
    (each : ∀ i ∈ U, i ∉ B → rise i ≤ crossing i + (if i ∈ A then band else 0) +
      (if i ∈ D then band + creditMax else 0) + transfer i)
    (deposited : ∀ i ∈ U, i ∈ B → rise i ≤ capMax) :
    ∑ i ∈ U, rise i ≤ ∑ i ∈ U, crossing i + (U ∩ A).card * band +
      (U ∩ D).card * (band + creditMax) + ∑ i ∈ U, transfer i + (U ∩ B).card * capMax := by
  have pointwise : ∀ i ∈ U, rise i ≤ crossing i + (if i ∈ A then band else 0) +
      (if i ∈ D then band + creditMax else 0) + transfer i + (if i ∈ B then capMax else 0) := by
    intro i member
    by_cases inB : i ∈ B
    · have := deposited i member inB
      simp only [inB, ↓reduceIte]
      omega
    · have := each i member inB
      simp only [inB, ↓reduceIte]
      omega
  refine (Finset.sum_le_sum pointwise).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const,
    Nat.mul_add]
  rfl

/-- Within one epoch, the churn left of the pending deposits stays. -/
private theorem run_depositCarry {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ∀ (one : .pectra ≤ y.fork) (two : .pectra ≤ x.fork),
      y.state.depositBalanceToConsume one = x.state.depositBalanceToConsume two :=
  Run.induction_of_same_epoch
    (fun w _ => ∀ (one : .pectra ≤ w.fork) (two : .pectra ≤ x.fork),
      w.state.depositBalanceToConsume one = x.state.depositBalanceToConsume two)
    (fun _ _ => rfl)
    (fun _ _ _ ok _ prior one two => by
      rw [show _ = _ from congrFun (depositCarry_processBlock (applySignedBlock_ok ok).2.1) one]
      exact prior one two)
    (fun _ _ lastEq cachedOk _ prior => by
      subst lastEq
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact prior)
    tail same

/-- Gains of distinct entries, each on a distinct list with a value, sum to at most the values.

Their keys number at most that list. -/
private theorem gain_sum_le {list due : List PendingConsolidation}
    {gain value : PendingConsolidation → ℕ} (key : PendingConsolidation → ℕ)
    (nodupList : list.Nodup) (nodupDue : due.Nodup)
    (into : ∀ c ∈ list, 0 < gain c → c ∈ due ∧ gain c = value c) :
    (list.map gain).sum ≤ (due.map value).sum ∧
      (((list.filter fun c => 0 < gain c).map key).toFinset).card ≤ due.length := by
  set S := list.filter fun c => 0 < gain c with hS
  have dropZero : (list.map gain).sum = (S.map gain).sum := by
    simpa only [hS, Nat.pos_iff_ne_zero] using (Base.sum_map_filter_ne_zero gain list).symm
  have nodupS : S.Nodup := nodupList.filter _
  have sub : S.toFinset ⊆ due.toFinset := by
    intro c member
    rw [List.mem_toFinset, hS, List.mem_filter, decide_eq_true_eq] at member
    exact List.mem_toFinset.mpr (into c member.1 member.2).1
  have values : (S.map gain).sum = (S.map value).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c member
    rw [hS, List.mem_filter, decide_eq_true_eq] at member
    exact (into c member.1 member.2).2
  refine ⟨?_, ?_⟩
  · rw [dropZero, values, ← List.sum_toFinset _ nodupS, ← List.sum_toFinset _ nodupDue]
    exact Finset.sum_le_sum_of_subset sub
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, ← List.toFinset_card_of_nodup nodupS,
      ← List.toFinset_card_of_nodup nodupDue]
    exact Finset.card_le_card sub


/-- The effective balances of the validators active in the next epoch rise by at most the gain. -/
theorem effectiveRise_le
  -- The epoch starts at `R`, right after its epoch transition.
  --
  -- One branch leads from `R` to the call's state `P`, inside the epoch.
  --
  -- Another leads from `R` to `y` in the next epoch.
  {g R P y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (tailP : Run config checks R P) (tailS : Run config checks R y) (caps : CapOrder preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (bands : preset.IncrementWithinUpwardBand)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The hysteresis holds at `R`.
    --
    -- The registry at `y` is within its limit.
    (hysteresis : Hysteresis R.state) (within : y.state.RegistryWithinLimit)
    -- The fork at `P` is Electra or later.
    (electra : .pectra ≤ P.fork)
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    -- The premises read a block count `n` through the debited set and the sync amounts.
    {n : ℕ} (debitedKeys : Finset ValidatorIndex) :
    -- Every read is at `P`.
    let state := P.state
    let epoch := getCurrentEpoch state
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let slots := preset.SLOTS_PER_EPOCH.toNat
    let p := parameters preset P.fork
    let positions := Finset.range state.validators.data.size
    let validator (i : ℕ) := state.validators.data[i]?
    let effective (i : ℕ) := balanceAt state i
    let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
    let cap (i : ℕ) :=
      ((validator i).map fun v => (withdrawalMaxEffectiveBalance preset P.fork v).toNat).getD 0
    let capMax := if .pectra ≤ P.fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
      else preset.MAX_EFFECTIVE_BALANCE.toNat
    let current (i : ℕ) := isActiveAt state epoch i
    let upcoming (i : ℕ) := isActiveAt state (epoch + 1) i
    let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
    let recent (i : ℕ) := before i || current i
    let slashed (i : ℕ) := ((validator i).map (·.slashed)).getD false
    let totalGwei := (getTotalActiveBalance state).toOption.getD 0
    let total := totalGwei.toNat
    let base (i : ℕ) := ((getBaseReward state totalGwei (UInt64.ofNat i)).toOption.getD 0).toNat
    let num := max 1 ((∑ i ∈ positions with before i, effective i) / inc)
    let den := max 1 (total / inc)
    let flagWeight := (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
    let seatReward := if .altair ≤ P.fork then ((syncParticipantReward state).toOption.getD 0).toNat
      else 0
    let seats (i : ℕ) := if altair : .altair ≤ P.fork then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let depositChurn := ((depositChurnLimit config state).toOption.getD 0).toNat
    let credit (i : ℕ) :=
      (if .altair ≤ P.fork then base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den)
       else 3 * (base i * max num den / den) + base i) + slots * sync i
    let syncProposer := if .altair ≤ P.fork then
        slots * preset.SYNC_COMMITTEE_SIZE.toNat *
          ((syncProposerReward (UInt64.ofNat seatReward)).toOption.getD 0).toNat
      else 0
    let proposerCredit := (∑ i ∈ positions with recent i, base i) + syncProposer
    let whistleblower := (∑ i ∈ positions with (validator i).any (fun v =>
        v.activationEpoch ≤ epoch && epoch < v.withdrawableEpoch), effective i) /
      p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
    let depositCredit := if electra : .pectra ≤ P.fork then
        (state.depositBalanceToConsume electra).toNat + depositChurn else 0
    let due := if electra : .pectra ≤ P.fork then
        (state.pendingConsolidations electra).data.toList.filter fun c =>
          ((validator c.sourceIndex.toNat).map fun v =>
            v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
      else []
    let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
    let proposers := if .altair ≤ P.fork then slots else 2 * slots
    let depositRecipients := if .pectra ≤ P.fork then preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
      else slots * preset.MAX_DEPOSITS.toNat
    let recipients := (if .pectra ≤ P.fork then depositRecipients else 0) + due.length + proposers
    let debited := ((if .shapella ≤ P.fork then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat else 0) +
      (if .pectra ≤ P.fork then preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat else 0)) * n
    -- The epoch also transfers balance to other validators, to a bounded number of recipients.
    --
    -- They are churn-limited deposits and due consolidations.
    --
    -- They are also proposer credits and whistleblower rewards.
    --
    -- Each recipient adds at most the upward band.
    let transfers := depositCredit + dueStake + proposerCredit + whistleblower
    -- From Electra a block deposit only queues.
    --
    -- The fork at `P` is Electra or later, so no block deposit credits a balance inside the epoch.
    let depositGain := if .pectra ≤ P.fork then 0 else depositRecipients * capMax
    let slashBack (i : ℕ) :=
      if slashed i then effective i / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0
    let syncP (i : ℕ) := n * sync i
    let creditMax := positions.sup fun i => if upcoming i then credit i else 0
    -- A validator below its cap rises only past the upward band, and by at most its balance.
    --
    -- The branch and the epoch transition bound that balance.
    let crossing := ∑ i ∈ positions with upcoming i,
      if effective i < cap i then
        (let top := actual i + slashBack i + syncP i + credit i
         if effective i + preset.upwardBand < top then top - effective i else 0)
      -- A validator at its cap rises only after a conversion, and then by at most its credits.
      --
      -- A conversion is a change of credentials.
      else (if preset.upwardBand < credit i then credit i else 0)
    let headroom := ∑ i ∈ positions with upcoming i, (capMax - effective i)
    -- Take a set of debited validators, at most the payload limits per block.
    debitedKeys.card ≤ debited →
    -- Off that set, a balance at `R` exceeds that at `P` by at most the slashing and sync amounts.
    (∀ v, v ∉ debitedKeys → actualBalanceAt R v.toNat ≤
      actualBalanceAt P v.toNat + slashBack v.toNat + syncP v.toNat) →
    -- Off that set, the largest effective balance stays.
    (∀ v validator, v ∉ debitedKeys → R.state.validators.data[v.toNat]? = some validator →
      ∃ later, P.state.validators.data[v.toNat]? = some later ∧
        withdrawalMaxEffectiveBalance preset P.fork later =
          withdrawalMaxEffectiveBalance preset R.fork validator) →
    ∑ i ∈ positions with upcoming i, (effectiveAt y i - effective i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand +
        debited * creditMax + transfers + depositGain)
  := by
  have hPR : P.fork = R.fork := Run.fork_eq_of_same_epoch tailP callEpoch
  obtain ⟨fR, r⟩ := R
  obtain ⟨F, q⟩ := P
  dsimp only at hPR
  subst fR
  intro state epoch inc slots p positions validator effective actual cap capMax current upcoming
    before recent slashed totalGwei total base num den flagWeight seatReward seats sync
    depositChurn credit syncProposer proposerCredit whistleblower depositCredit due dueStake
    proposers depositRecipients recipients debited transfers depositGain slashBack syncP creditMax
    crossing headroom debitedCard offDebited capsKept
  have altair : .altair ≤ F := Nat.le_trans (by decide) electra
  -- The branch of `y` leaves the epoch at one slot, from its last state `z` in the epoch.
  obtain ⟨z, z', toZ, edge, fromZ', zEpoch, z'Epoch⟩ := Run.split_next tailS next
  have zFork : z.fork = F := Run.fork_eq_of_same_epoch toZ zEpoch
  obtain ⟨fZ, zs⟩ := z
  dsimp only at zFork
  subst fZ
  -- The registries of `R` and of `z` are within the limit, since the registry of `y` is.
  have withinR : r.RegistryWithinLimit := Nat.le_trans tailS.registryLifecycle.size_le within
  have withinZ : zs.RegistryWithinLimit :=
    Nat.le_trans ((Run.nil.snoc (.slot edge)).append fromZ').registryLifecycle.size_le within
  -- The epoch `e` of the branches, and the next one.
  obtain ⟨e, he⟩ : ∃ e, getCurrentEpoch r = e := ⟨_, rfl⟩
  have epochP : getCurrentEpoch q = e := callEpoch.trans he
  have epochZ : getCurrentEpoch zs = e := zEpoch.trans he
  have nextR : (getCurrentEpoch y.state).toNat = e.toNat + 1 := by rw [← he]; exact next
  have small := (getCurrentEpoch y.state).toNat_lt
  have nextNat : (e + 1).toNat = e.toNat + 1 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    omega
  have fixedNext : e + 1 ≤ activityFixedEpoch r := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, nextNat, he]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have fixedNow : e ≤ activityFixedEpoch r := he ▸ getCurrentEpoch_le_activityFixedEpoch r
  have fixedBefore : getPreviousEpoch r ≤ activityFixedEpoch r :=
    UInt64.le_trans (getPreviousEpoch_le r) (getCurrentEpoch_le_activityFixedEpoch r)
  -- What the states of the epoch keep from `R`.
  have activeP := activeKept_of_chainSteps tailP.chainSteps
  have activeZ := activeKept_of_chainSteps toZ.chainSteps
  have keptP : EffectiveKept r q := tailP.effectiveKept_of_same_epoch callEpoch
  have keptZ : EffectiveKept r zs := toZ.effectiveKept_of_same_epoch zEpoch
  have growsP := tailP.registryLifecycle.size_le
  have growsZ := toZ.registryLifecycle.size_le
  have keysP := (validatorKeys_prefix_and_distinct_of_chainSteps tailP.chainSteps).1
  have keysZ := (validatorKeys_prefix_and_distinct_of_chainSteps toZ.chainSteps).1
  have committeeP := Run.currentSyncCommittee_eq_of_same_epoch tailP callEpoch
  have committeeZ := Run.currentSyncCommittee_eq_of_same_epoch toZ zEpoch
  -- The reachable invariants.
  have histZ := history.append toZ
  have histP := history.append tailP
  have invG : Invariant g.state := genesis.invariant
  have invR := Run.invariant invG history
  have invZ := Run.invariant invG histZ
  have invP := Run.invariant invG histP
  have holdsZ : PendingConsolidationInvariant config zs := fun electra =>
    histZ.pendingConsolidation_invariant genesis electra withdrawDelay
  have holdsP : PendingConsolidationInvariant config q := fun electra =>
    histP.pendingConsolidation_invariant genesis electra withdrawDelay
  have holdsR : PendingConsolidationInvariant config r := fun electra =>
    history.pendingConsolidation_invariant genesis electra withdrawDelay
  -- The slashes, exits, withdrawal epochs and queues inside the epoch.
  have reachable : ∀ {w : ForkedBeaconState preset}, Run config checks ⟨F, r⟩ w →
      PendingConsolidationInvariant config w.state :=
    fun pre electra =>
      (history.append pre).pendingConsolidation_invariant genesis electra withdrawDelay
  have queueP := run_queueFrom tailP altair callEpoch withdrawDelay reachable
  have queueZ := run_queueFrom toZ altair zEpoch withdrawDelay reachable
  have wdP := Run.withdrawableKept_of_same_epoch tailP electra callEpoch invR.balancesMatch
  have wdZ := Run.withdrawableKept_of_same_epoch toZ electra zEpoch invR.balancesMatch
  -- The slot that ends the epoch.
  have nextZ : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch zs).toNat + 1 := by
    rw [z'Epoch, epochZ]; exact nextR
  obtain ⟨cached, justified, scored, rewarded, reset, beforeState, cachedOk, justifiedOk,
    scoredOk, rewardedOk, lower, pendingOk, resetSlot, resetSize, resetActive, resetKept,
    resetLife, resetWd, resetSlashed, resetExits, resetMatch, resetHolds, resetQueue, resetCarry,
    updateBound⟩ :=
    rise_edge edge altair electra nextZ
  -- The sums of effective balances active in an epoch up to the fixed one read the same.
  have sumPR : ∀ ep ≤ activityFixedEpoch r,
      ∑ i ∈ (Finset.range q.validators.data.size).filter (fun i => isActiveAt q ep i = true),
        ((q.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 :=
    fun ep le => activeSum_eq (fun i => activeP ep le i) keptP growsP
  have sumZR : ∀ ep ≤ activityFixedEpoch r,
      ∑ i ∈ (Finset.range zs.validators.data.size).filter (fun i => isActiveAt zs ep i = true),
        ((zs.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 :=
    fun ep le => activeSum_eq (fun i => activeZ ep le i) keptZ growsZ
  have prevP : getPreviousEpoch q = getPreviousEpoch r := by
    unfold getPreviousEpoch; rw [epochP, he]
  have prevZ : getPreviousEpoch zs = getPreviousEpoch r := by
    unfold getPreviousEpoch; rw [epochZ, he]
  -- The states of the epoch read the total of `R`, errors included.
  have totalPR : getTotalActiveBalance q = getTotalActiveBalance r :=
    DirectSafety.total_active_congr
      (activeP.mono (getCurrentEpoch_le_activityFixedEpoch r)) (epochP.trans he.symm) keptP
  have totalZR : getTotalActiveBalance zs = getTotalActiveBalance r :=
    DirectSafety.total_active_congr
      (activeZ.mono (getCurrentEpoch_le_activityFixedEpoch r)) (epochZ.trans he.symm) keptZ
  have resetEpoch : getCurrentEpoch reset = e := by
    rw [← epochZ]; simp only [getCurrentEpoch, resetSlot]
  have totalResetZ : getTotalActiveBalance reset = getTotalActiveBalance zs :=
    DirectSafety.total_active_congr
      (fun ep le i =>
        resetActive ep (UInt64.le_trans le (getCurrentEpoch_le_activityFixedEpoch zs)) i)
      (resetEpoch.trans epochZ.symm) resetKept
  -- The epoch end reads the churn of the pending deposits, so the total read succeeds.
  obtain ⟨T, totalOk⟩ : ∃ T, getTotalActiveBalance q = .ok T := by
    have pending := pendingOk
    unfold processPendingBalances at pending
    simp only [electra, ↓reduceDIte] at pending
    obtain ⟨deposited, depositedOk, -⟩ := bind_ok_iff.mp pending
    obtain ⟨churn, -, -, -, -, -, -, churned, -⟩ := pendingDeposits_pass depositedOk
    rw [totalPR, ← totalZR, ← totalResetZ]
    cases h : getTotalActiveBalance reset with
    | error err =>
      unfold depositChurnLimit at churned
      split at churned <;>
        simp [getActivationChurnLimit, getExitChurnLimit, getActivationExitChurnLimit,
          getBalanceChurnLimit, h, bind, Except.bind] at churned
    | ok t => exact ⟨t, rfl⟩
  have totalGweiEq : totalGwei = T := by simp only [totalGwei, state, totalOk]; rfl
  have totalR : total = max inc
      (∑ i ∈ (Finset.range r.validators.data.size).filter (fun i => isActiveAt r e i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) := by
    rw [← sumPR e fixedNow, show total = T.toNat by simp only [total, totalGweiEq],
      getTotalActiveBalance_toNat totalOk, activeBalanceTotal, epochP]
  have numR : num = max 1
      ((∑ i ∈ (Finset.range r.validators.data.size).filter
        (fun i => isActiveAt r (getPreviousEpoch r) i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) / inc) := by
    rw [← sumPR _ fixedBefore]
    simp only [num, positions, before, effective, balanceAt, state, prevP]
  -- The positions active in an epoch up to the fixed one are the same at `R`, `P` and `z`.
  have filterP : ∀ ep ≤ activityFixedEpoch r,
      (Finset.range q.validators.data.size).filter (fun i => isActiveAt q ep i = true) =
        (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true) :=
    fun ep le => activeFilter_eq (fun i => activeP ep le i) growsP
  have filterZ : ∀ ep ≤ activityFixedEpoch r,
      (Finset.range zs.validators.data.size).filter (fun i => isActiveAt zs ep i = true) =
        (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true) :=
    fun ep le => activeFilter_eq (fun i => activeZ ep le i) growsZ
  -- The effective balances of the old positions read the same at `R`, `P` and `z`.
  have effPR : ∀ i < r.validators.data.size, effective i = effectiveAt ⟨F, r⟩ i :=
    fun i inside => keptP i inside
  have effZR : ∀ i < r.validators.data.size, effectiveAt ⟨F, zs⟩ i = effectiveAt ⟨F, r⟩ i :=
    fun i inside => keptZ i inside
  -- The state that the rewards read is the last state of the epoch, after justification.
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  have justifiedSame :=
    (show EpochStage.Edge config checks .justification cached justified from justifiedOk).records
      ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have Jvalidators : justified.validators = zs.validators := by rw [justifiedSame.1, cachedEq]
  have withinJ : justified.RegistryWithinLimit :=
    (congrArg (·.data.size) Jvalidators).trans_le withinZ
  have Jbalances : justified.balances = zs.balances := by rw [justifiedSame.2.1, cachedEq]
  have JEpoch : getCurrentEpoch justified = e := by
    rw [← epochZ]; simp only [getCurrentEpoch, justifiedSame.2.2.2.2, cachedEq]
  have JPrev : getPreviousEpoch justified = getPreviousEpoch r := by
    unfold getPreviousEpoch; rw [JEpoch, he]
  have sumJ : ∀ ep,
      ∑ i ∈ (Finset.range justified.validators.data.size).filter
          (fun i => isActiveAt justified ep i = true),
        ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range zs.validators.data.size).filter (fun i => isActiveAt zs ep i = true),
        ((zs.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 := by
    intro ep
    have same : ∀ i, isActiveAt justified ep i = isActiveAt zs ep i := fun i => by
      simp only [isActiveAt, Jvalidators]
    simp only [same, Jvalidators]
  have totalJ : max inc (∑ i ∈ (Finset.range justified.validators.data.size).filter
      (fun i => isActiveAt justified (getCurrentEpoch justified) i = true),
      ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) = total := by
    rw [sumJ, JEpoch, sumZR e fixedNow, totalR]
  have numJ : max 1 ((∑ i ∈ (Finset.range justified.validators.data.size).filter
      (fun i => isActiveAt justified (getPreviousEpoch justified) i = true),
      ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) / inc) = num := by
    rw [sumJ, JPrev, sumZR _ fixedBefore, numR]
  -- The rewards credit each old position at most its flag credit.
  obtain ⟨flagP, flagEq⟩ : ∃ fl : ℕ → ℕ, ∀ i, fl i = (if .altair ≤ F then
      base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den)
      else 3 * (base i * max num den / den) + base i) := ⟨_, fun _ => rfl⟩
  have creditEq : ∀ i, credit i = flagP i + slots * sync i := by
    intro i; rw [flagEq]
  have effJ : ∀ i < r.validators.data.size,
      ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 = effective i := by
    intro i inside
    rw [effPR i inside, ← effZR i inside]
    simp only [effectiveAt, Jvalidators]
  have balJ : ∀ i, ((justified.balances.data[i]?).map (·.toNat)).getD 0 =
      actualBalanceAt ⟨F, zs⟩ i := by
    intro i
    simp only [actualBalanceAt, Jbalances]
  -- A base reward read at the epoch end is the one read at `P`.
  have totalJZ : getTotalActiveBalance justified = getTotalActiveBalance zs := by
    unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
    rw [show getCurrentEpoch justified = getCurrentEpoch zs by rw [JEpoch, epochZ]]
    simp only [Jvalidators]
  -- The states of the epoch hold the effective balances of `R`.
  have mapZP : ∀ i < r.validators.data.size, (q.validators.data[i]?).map (·.effectiveBalance) =
      (zs.validators.data[i]?).map (·.effectiveBalance) := by
    intro i inside
    have insideZ := Nat.lt_of_lt_of_le inside growsZ
    have insideP := Nat.lt_of_lt_of_le inside growsP
    have one := effPR i inside
    have two := effZR i inside
    simp only [effective, balanceAt, state, effectiveAt] at one two
    rw [Array.getElem?_eq_getElem insideZ, Array.getElem?_eq_getElem insideP]
    rw [Array.getElem?_eq_getElem insideZ] at two
    rw [Array.getElem?_eq_getElem insideP] at one
    simp only [Option.map_some, Option.getD_some] at one two ⊢
    exact congrArg some (UInt64.toNat_inj.mp (one.trans two.symm))
  have baseRead : ∀ i < r.validators.data.size, ∀ t reward,
      getTotalActiveBalance justified = .ok t →
      getBaseReward justified t i.toUInt64 = .ok reward → reward.toNat ≤ base i := by
    intro i inside t reward tOk read
    rw [totalJZ, totalZR, ← totalPR, totalOk, Except.ok.injEq] at tOk
    subst tOk
    have small := toNat_toUInt64_of_lt withinJ
      (show i < justified.validators.data.size by
        rw [Jvalidators]; exact Nat.lt_of_lt_of_le inside growsZ)
    have mapEq : (q.validators.data[i.toUInt64.toNat]?).map (·.effectiveBalance) =
        (justified.validators.data[i.toUInt64.toNat]?).map (·.effectiveBalance) := by
      rw [small, Jvalidators]
      exact mapZP i inside
    have insideP : i.toUInt64.toNat < q.validators.data.size := by
      rw [small]; exact Nat.lt_of_lt_of_le inside growsP
    rw [← getBaseReward_congr insideP mapEq] at read
    simp only [base, totalGweiEq, state, ← Nat.toUInt64_eq, read, Except.toOption,
      Option.getD_some, le_refl]
  have rewardBound : ∀ i < r.validators.data.size, actualBalanceAt ⟨F, rewarded⟩ i ≤
      actualBalanceAt ⟨F, zs⟩ i + flagP i := by
    intro i inside
    have insideJ : i < justified.validators.data.size := by
      rw [Jvalidators]; exact Nat.lt_of_lt_of_le inside growsZ
    have bound := (processRewardsAndPenalties_balance_le_of_inactivityUpdates altair
      withinJ scoredOk rewardedOk i insideJ (base := base i)
      (baseRead i inside)).1
    dsimp only at bound
    rw [totalJ, numJ, balJ] at bound
    simp only [flagEq, altair, ↓reduceIte, den, flagWeight]
    exact bound
  -- The validators of `P` active in the next epoch are old, and active then at `R`, `z` and later.
  have fixedZ : activityFixedEpoch zs = activityFixedEpoch r := by
    simp only [activityFixedEpoch, epochZ, he]
  have upcomingR : ∀ i, upcoming i = isActiveAt r (e + 1) i := by
    intro i
    show isActiveAt q (getCurrentEpoch q + 1) i = _
    rw [epochP]
    exact activeP _ fixedNext i
  have upcomingZ : ∀ i, isActiveAt zs (e + 1) i = isActiveAt r (e + 1) i :=
    fun i => activeZ _ fixedNext i
  have upcomingReset : ∀ i, isActiveAt reset (e + 1) i = isActiveAt r (e + 1) i :=
    fun i => (resetActive _ (fixedZ ▸ fixedNext) i).trans (upcomingZ i)
  have insideU : ∀ i, upcoming i = true → i < r.validators.data.size := by
    intro i up
    rw [upcomingR] at up
    obtain ⟨v, found, -⟩ := isActiveAt_eq_true_iff.mp up
    exact (Array.getElem?_eq_some_iff.mp found).1
  -- The pending balances credit at most the churn and the due consolidations.
  obtain ⟨pd, cs, pdKeys, csKeys, pendingBound, pdCard, pdOff, csCard, csOff, pdSum, csSum⟩ :
      ∃ (pd cs : ℕ → ℕ) (pdKeys csKeys : Finset ℕ),
        (∀ i < r.validators.data.size, actualBalanceAt ⟨F, beforeState⟩ i ≤
          actualBalanceAt ⟨F, reset⟩ i + pd i + cs i) ∧
        pdKeys.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        (∀ i ∉ pdKeys, pd i = 0) ∧ csKeys.card ≤ due.length ∧ (∀ i ∉ csKeys, cs i = 0) ∧
        ∑ i ∈ positions with upcoming i, pd i ≤ depositCredit ∧
        ∑ i ∈ positions with upcoming i, cs i ≤ dueStake := by
    unfold processPendingBalances at pendingOk
    simp only [electra, ↓reduceDIte] at pendingOk
    obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp pendingOk
    have matchedReset := resetMatch invZ.balancesMatch
    obtain ⟨pd, pdKeys, pdCard, pdOff, pdBound, pdSumFn⟩ :=
      rise_pendingDeposits depositedOk matchedReset
    obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass consolidatedOk
    obtain ⟨-, csBound⟩ := passConsolidations_gain passed
    have depositedSlot : deposited.slot = reset.slot :=
      (frame_processPendingDeposits depositedOk).slot
    have depositedEpoch : getCurrentEpoch deposited = e := by
      rw [← resetEpoch]; simp only [getCurrentEpoch, depositedSlot]
    have depositedQueue : deposited.pendingConsolidations electra =
        zs.pendingConsolidations electra := by
      rw [show deposited.pendingConsolidations = reset.pendingConsolidations from
        processPendingDeposits_pendingConsolidations depositedOk, resetQueue]
    have depositedRead := pendingDeposits_validators depositedOk
    -- Every entry of the queue at `z` that can pay is in the due list of `P`, with its value.
    have into : ∀ c ∈ (deposited.pendingConsolidations electra).data.toList,
        0 < consolidationGain deposited (getCurrentEpoch deposited + 1) c →
        c ∈ due ∧ consolidationGain deposited (getCurrentEpoch deposited + 1) c =
          effective c.sourceIndex.toNat := by
      intro c member positive
      have memberZ : c ∈ (zs.pendingConsolidations electra).data.toList := by
        rw [← depositedQueue]; exact member
      obtain ⟨vReset, readReset, -, ordered, -⟩ :=
        ((resetHolds holdsZ) electra).2 c (by rw [resetQueue]; exact memberZ)
      have insideReset := (Array.getElem?_eq_some_iff.mp readReset).1
      have readDep : deposited.validators.data[c.sourceIndex.toNat]? = some vReset := by
        rw [depositedRead _ insideReset]; exact readReset
      have gainEq : consolidationGain deposited (getCurrentEpoch deposited + 1) c =
          if vReset.slashed = false ∧ vReset.withdrawableEpoch ≤ getCurrentEpoch deposited + 1
          then vReset.effectiveBalance.toNat else 0 := by
        simp only [consolidationGain, readDep]
      rw [gainEq] at positive ⊢
      split at positive
      swap
      · exact absurd positive (Nat.lt_irrefl 0)
      rename_i cond
      obtain ⟨clear, dueReset⟩ := cond
      rw [depositedEpoch] at dueReset
      have dueNat := UInt64.le_iff_toNat_le.mp dueReset
      rw [nextNat] at dueNat
      have exitLe : vReset.exitEpoch.toNat ≤ e.toNat := by omega
      obtain ⟨vZ, readZ, -, -, assignedZ⟩ := (holdsZ electra).2 c memberZ
      -- The entry was already queued at `R`.
      have inR : c ∈ (r.pendingConsolidations electra).data.toList := by
        have queued := (queueZ (r.pendingConsolidations electra).data.toList
          (fun _ => ⟨fun _ h => h, fun _ h => .inl h⟩)) electra
        rcases queued.2 c memberZ with listed | ⟨w, readW, later⟩
        · exact listed
        · rw [readZ, Option.some.injEq] at readW
          subst readW
          obtain ⟨later', readLater, kept⟩ := resetLife.validators _ _ readZ
          rw [readReset, Option.some.injEq] at readLater
          subst later'
          have exitSame := kept.exitEpoch assignedZ
          rw [he] at later
          have := UInt64.lt_iff_toNat_lt.mp later
          rw [← exitSame] at this
          omega
      obtain ⟨vR, readR, -, -, assignedR⟩ := (holdsR electra).2 c inR
      -- The withdrawal epoch at `R` is due by the next epoch.
      obtain ⟨-, movedZ⟩ := wdZ _ vR vZ readR readZ assignedR
      have wdLe' := (resetWd _ vZ vReset readZ readReset assignedZ).1
      have clearZ : vZ.slashed = false := by
        cases flag : vZ.slashed
        · rfl
        · have := resetSlashed _ vZ vReset readZ readReset flag
          rw [this] at clear
          cases clear
      have wdR : vR.withdrawableEpoch ≤ e + 1 := by
        rcases movedZ with slashedZ | same
        · rw [slashedZ] at clearZ; cases clearZ
        · rw [← same]; exact UInt64.le_trans wdLe' dueReset
      -- At `P` the source is slashed or due.
      obtain ⟨wQ, readQ, -⟩ := tailP.registryLifecycle.validators _ vR readR
      obtain ⟨-, movedQ⟩ := wdP _ vR wQ readR readQ assignedR
      have inQ := ((queueP (r.pendingConsolidations electra).data.toList
        (fun _ => ⟨fun _ h => h, fun _ h => .inl h⟩)) electra).1 c inR
      have insideR := (Array.getElem?_eq_some_iff.mp readR).1
      refine ⟨?_, ?_⟩
      · simp only [due, electra, dite_true, List.mem_filter]
        refine ⟨inQ, ?_⟩
        simp only [validator, state, readQ, Option.map_some, Option.getD_some, Bool.or_eq_true,
          decide_eq_true_eq]
        rcases movedQ with slashedQ | same
        · exact .inl slashedQ
        · right
          rw [same]
          show vR.withdrawableEpoch ≤ getCurrentEpoch q + 1
          rw [epochP]
          exact wdR
      · rw [ite_eq_left ⟨clear, by rw [depositedEpoch]; exact dueReset⟩]
        have one := resetKept _ (Nat.lt_of_lt_of_le insideR growsZ)
        simp only [effectiveAt, readReset, readZ, Option.map_some, Option.getD_some] at one
        rw [one, effPR _ insideR, ← effZR _ insideR]
        simp [effectiveAt, readZ]
    have nodupZ : (zs.pendingConsolidations electra).data.toList.Nodup :=
      List.Nodup.of_map _ (holdsZ electra).1
    have nodupList : (deposited.pendingConsolidations electra).data.toList.Nodup := by
      rw [depositedQueue]; exact nodupZ
    have nodupDue : due.Nodup := by
      simp only [due, electra, dite_true]
      exact (List.Nodup.of_map _ (holdsP electra).1).filter _
    obtain ⟨gainSum, keysCard⟩ := gain_sum_le (·.targetIndex.toNat) nodupList nodupDue into
    -- The churn of the pending deposits reads the total active balance of `P`.
    obtain ⟨churn, -, -, -, -, -, -, churned, -⟩ := pendingDeposits_pass depositedOk
    -- The churn reads only the total, which `P` reads too.
    have churnValue : churn.toNat = depositChurn := by
      have same : depositChurnLimit config q = depositChurnLimit config reset := by
        unfold depositChurnLimit getActivationChurnLimit getExitChurnLimit
          getActivationExitChurnLimit getBalanceChurnLimit
        rw [totalPR, ← totalZR, ← totalResetZ]
      simp only [depositChurn, state, same, churned, Except.toOption, Option.getD_some]
    have carry : (reset.depositBalanceToConsume electra).toNat =
        (q.depositBalanceToConsume electra).toNat := by
      rw [resetCarry, run_depositCarry toZ zEpoch electra electra,
        ← run_depositCarry tailP callEpoch electra electra]
    refine ⟨pd, fun i => ((deposited.pendingConsolidations electra).data.toList.map fun c =>
        if c.targetIndex.toNat = i then
          consolidationGain deposited (getCurrentEpoch deposited + 1) c else 0).sum, pdKeys,
      (((deposited.pendingConsolidations electra).data.toList.filter fun c =>
        0 < consolidationGain deposited (getCurrentEpoch deposited + 1) c).map
          (·.targetIndex.toNat)).toFinset, fun i inside => ?_, pdCard,
      pdOff, keysCard, fun i absent => ?_, ?_, ?_⟩
    · have one := csBound i
      have two := pdBound i (Nat.lt_of_lt_of_le inside (Nat.le_trans growsZ resetSize))
      have same : actualBalanceAt ⟨F, beforeState⟩ i = actualBalanceAt ⟨F, result.1⟩ i := by
        simp only [actualBalanceAt, balances]
      dsimp only at one two same ⊢
      omega
    · apply List.sum_eq_zero
      intro x member
      obtain ⟨c, cMem, rfl⟩ := List.mem_map.mp member
      split
      · rename_i hit
        by_contra nonzero
        apply absent
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨c, List.mem_filter.mpr ⟨cMem, decide_eq_true (Nat.pos_of_ne_zero nonzero)⟩, hit⟩
      · rfl
    · have bound := pdSumFn (positions.filter fun i => upcoming i = true) churn churned
        (fun i member => by
          have up := (Finset.mem_filter.mp member).2
          rw [upcomingR, ← upcomingReset] at up
          obtain ⟨v, found, active⟩ := isActiveAt_eq_true_iff.mp up
          refine ⟨v, found, ?_⟩
          have ordered := resetExits invZ.exitsOrdered v (Array.mem_of_getElem? found)
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
          rw [resetEpoch]
          exact UInt64.not_lt.mpr (UInt64.le_of_lt (UInt64.lt_of_lt_of_le active.2 ordered)))
      simp only [depositCredit, electra, dite_true]
      rw [← carry, ← churnValue]
      exact bound
    · have swap : ∀ l : List PendingConsolidation,
          ∑ i ∈ positions with upcoming i, (l.map fun c => if c.targetIndex.toNat = i then
            consolidationGain deposited (getCurrentEpoch deposited + 1) c else 0).sum ≤
          (l.map (consolidationGain deposited (getCurrentEpoch deposited + 1))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons c rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, Finset.sum_ite_eq]
          split <;> omega
      refine (swap _).trans (gainSum.trans (le_of_eq ?_))
      rfl
  -- The corrections of the branch of `y` inside the epoch.
  have bc := Run.balanceCorrections_of_same_epoch toZ electra zEpoch invR.balancesMatch
    invR.exitsOrdered
  extract_lets stateZ pZ positionsZ validatorZ effectiveZ currentZ beforeZ recentZ
    slashedZ totalZ baseZ seatRewardZ seatsZ syncZ syncProposerZ
    proposerCreditZ whistleblowerZ slashBackZ blocksZ debitedZ blockDepositsZ creditedZ at bc
  obtain ⟨debS, creditedKeys, pc, dep, -, -, -, upS, -, electraDep, -,
    ⟨slashedNow, slashedFacts, pcSlashed⟩, converted,
    ⟨proposerKeys, depositKeys, credSplit, propCard, -, pcOff, -⟩, -, -, -⟩ := bc
  have depZero : ∀ v, dep v = 0 := electraDep electra
  -- The reads of the branch of `y` are those of `P`.
  have totalZeq : totalZ = totalGwei := by
    simp only [totalZ, stateZ, totalGwei, state, totalZR, totalPR]
  have rewardZP : syncParticipantReward zs = syncParticipantReward q := by
    unfold syncParticipantReward
    rw [totalZR, totalPR]
  have seatRewardZeq : seatRewardZ = seatReward := by
    simp only [seatRewardZ, seatReward, stateZ, state, rewardZP]
  have syncProposerZeq : syncProposerZ = syncProposer := by
    simp only [syncProposerZ, syncProposer, seatRewardZeq]
  have pubkeyZP : ∀ i < r.validators.data.size,
      (zs.validators.data[i]?).map (·.pubkey) = (q.validators.data[i]?).map (·.pubkey) := by
    intro i inside
    obtain ⟨vR, readR⟩ : ∃ v, r.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨wZ, readZ, keyZ⟩ := validators_getElem?_of_validatorKeys_prefix keysZ readR
    obtain ⟨wP, readP, keyP⟩ := validators_getElem?_of_validatorKeys_prefix keysP readR
    simp only [readZ, readP, Option.map_some, keyZ, keyP]
  have syncZeq : ∀ i < r.validators.data.size, syncZ i = sync i := by
    intro i inside
    simp only [syncZ, sync, seatRewardZeq]
    congr 1
    simp only [seatsZ, seats]
    rw [dite_eq_left_of_eq_true (eq_true altair), dite_eq_left_of_eq_true (eq_true altair)]
    refine seats_eq altair altair ?_ (pubkeyZP i inside)
    rw [committeeZ altair altair, committeeP altair altair]
  have baseZeq : ∀ i < r.validators.data.size, baseZ i = base i := by
    intro i inside
    have small : (UInt64.ofNat i).toNat = i := by
      rw [← Nat.toUInt64_eq]
      exact toNat_toUInt64_of_lt withinR inside
    simp only [baseZ, base, stateZ, state, totalZeq]
    have same : (q.validators.data[(UInt64.ofNat i).toNat]?).map (·.effectiveBalance) =
        (zs.validators.data[(UInt64.ofNat i).toNat]?).map (·.effectiveBalance) := by
      rw [small]; exact mapZP i inside
    have insideP : (UInt64.ofNat i).toNat < q.validators.data.size := by
      rw [small]; exact Nat.lt_of_lt_of_le inside growsP
    rw [← getBaseReward_congr insideP same]
  have setP : positions.filter (fun i => recent i = true) =
      (Finset.range r.validators.data.size).filter
        (fun i => isActiveAt r (getPreviousEpoch r) i = true) ∪
      (Finset.range r.validators.data.size).filter (fun i => isActiveAt r e i = true) := by
    simp only [positions, recent, before, current, state, epoch, Bool.or_eq_true,
      Finset.filter_or]
    rw [prevP, epochP, filterP _ fixedBefore, filterP _ fixedNow]
  have recentZeq : ∑ i ∈ positionsZ with recentZ i, baseZ i =
      ∑ i ∈ positions with recent i, base i := by
    have setZ : positionsZ.filter (fun i => recentZ i = true) =
        (Finset.range r.validators.data.size).filter
          (fun i => isActiveAt r (getPreviousEpoch r) i = true) ∪
        (Finset.range r.validators.data.size).filter (fun i => isActiveAt r e i = true) := by
      simp only [positionsZ, recentZ, beforeZ, currentZ, stateZ, Bool.or_eq_true,
        Finset.filter_or]
      rw [prevZ, epochZ, filterZ _ fixedBefore, filterZ _ fixedNow]
    rw [setZ, setP]
    refine Finset.sum_congr rfl fun i member => baseZeq i ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at member
    rcases member with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  -- The positions below the registry size are indices.
  have toIdx : ∀ i < r.validators.data.size, (UInt64.ofNat i).toNat = i := by
    intro i inside
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le inside
      (Nat.le_trans withinR (Nat.le_of_lt preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt)))
  have slotsPos : 0 < slots := by
    by_contra zero
    have zero : slots = 0 := by omega
    have epochY := getCurrentEpoch_toNat y.state
    have epochR := getCurrentEpoch_toNat r
    simp only [slots] at zero
    rw [zero, Nat.div_zero] at epochY epochR
    rw [he] at epochR
    omega
  -- The blocks of the epoch fit its slots.
  have blocksLe : toZ.blockCount ≤ slots := by
    simpa only [epochZ, ← he, Nat.add_sub_cancel_left, Nat.one_mul] using
      toZ.blockCount_le_epochs slotsPos
  -- The largest effective balances are at most the largest of the fork.
  have capLe : ∀ v : Validator, (withdrawalMaxEffectiveBalance preset F v).toNat ≤ capMax := by
    intro v
    simp only [capMax, electra, ↓reduceIte, withdrawalMaxEffectiveBalance, getMaxEffectiveBalance]
    split
    · exact Nat.le_refl _
    · exact UInt64.le_iff_toNat_le.mp caps.compounding
  have cappedR := history.effectiveBalance_capped genesis caps
  -- The crossing of each validator.
  obtain ⟨cross, crossEq⟩ : ∃ f : ℕ → ℕ, ∀ i, f i = (if effective i < cap i then
      (if effective i + preset.upwardBand < actual i + slashBack i + syncP i + credit i then
        actual i + slashBack i + syncP i + credit i - effective i else 0)
      else (if preset.upwardBand < credit i then credit i else 0)) := ⟨_, fun _ => rfl⟩
  have crossingEq : crossing = ∑ i ∈ positions with upcoming i, cross i := by
    simp only [crossing, crossEq]
  -- The rise of each validator active in the next epoch.
  have each : ∀ i ∈ positions, upcoming i = true →
      effectiveAt y i - effective i ≤ capMax - effective i ∧
      (UInt64.ofNat i ∉ debitedKeys → effectiveAt y i - effective i ≤ cross i +
        (if pc (UInt64.ofNat i) + (pd i + cs i) = 0 then 0
          else preset.upwardBand) + (pc (UInt64.ofNat i) + (pd i + cs i))) ∧
      (UInt64.ofNat i ∈ debitedKeys → effectiveAt y i - effective i ≤ preset.upwardBand +
        credit i + (pc (UInt64.ofNat i) + (pd i + cs i))) := by
    intro i member up
    have inside := insideU i up
    have idx := toIdx i inside
    obtain ⟨vR, readR⟩ : ∃ v, r.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨vZ, readZ⟩ : ∃ v, zs.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside growsZ)⟩
    have effR : effective i = vR.effectiveBalance.toNat := by
      rw [effPR i inside]; simp [effectiveAt, readR]
    have effZ : vZ.effectiveBalance.toNat = vR.effectiveBalance.toNat := by
      have := effZR i inside
      simpa [effectiveAt, readZ, readR] using this
    have insideZ' : i < z'.state.validators.data.size :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le inside growsZ)
        (Run.nil.snoc (.slot edge)).registryLifecycle.size_le
    have yEff : effectiveAt y i = effectiveAt z' i :=
      fromZ'.effectiveKept_of_same_epoch z'Epoch.symm i insideZ'
    have upd := updateBound i vZ readZ
    rw [← yEff, effZ, ← effR] at upd
    -- The balance at the update.
    have balChain : actualBalanceAt ⟨F, beforeState⟩ i ≤
        actualBalanceAt ⟨F, zs⟩ i + flagP i + (0 + pd i + cs i) := by
      have a := pendingBound i inside
      have b := lower i
      have c := rewardBound i inside
      dsimp only at a b c ⊢
      omega
    -- The branch of `y` inside the epoch.
    have upI := upS (UInt64.ofNat i)
    rw [idx, syncZeq i inside] at upI
    have blocksI : blocksZ * sync i ≤ slots * sync i := Nat.mul_le_mul_right _ blocksLe
    have convI : (withdrawalMaxEffectiveBalance preset F vZ).toNat ≠
        (withdrawalMaxEffectiveBalance preset F vR).toNat →
        actualBalanceAt ⟨F, zs⟩ i ≤ preset.MIN_ACTIVATION_BALANCE.toNat + blocksZ * sync i +
          pc (UInt64.ofNat i) + dep (UInt64.ofNat i) := by
      intro differ
      have := converted (UInt64.ofNat i) vR vZ (by rw [idx]; exact readR) (by rw [idx]; exact readZ)
        (fun same => differ (by rw [same]))
      rw [idx, syncZeq i inside] at this
      exact this
    have actI : (withdrawalMaxEffectiveBalance preset F vR).toNat ≤ effective i →
        (withdrawalMaxEffectiveBalance preset F vZ).toNat ≠
          (withdrawalMaxEffectiveBalance preset F vR).toNat →
        preset.MIN_ACTIVATION_BALANCE.toNat ≤ effective i := by
      intro le _
      have low : preset.MIN_ACTIVATION_BALANCE.toNat ≤
          (withdrawalMaxEffectiveBalance preset F vR).toNat := by
        simp only [withdrawalMaxEffectiveBalance, electra, ↓reduceIte, getMaxEffectiveBalance]
        split
        · exact UInt64.le_iff_toNat_le.mp caps.compounding
        · exact Nat.le_refl _
      omega
    have one := rise_one (EB := effective i) (effY := effectiveAt y i)
      (band := preset.upwardBand) (bal := actualBalanceAt ⟨F, beforeState⟩ i)
      (aZ := actualBalanceAt ⟨F, zs⟩ i) (aR := actualBalanceAt ⟨F, r⟩ i) (aP := actual i)
      (flag := flagP i) (extra := 0 + pd i + cs i) (blocksSync := blocksZ * sync i)
      (slotsSync := slots * sync i) (pc := pc (UInt64.ofNat i)) (dep := dep (UInt64.ofNat i))
      (slashBack := slashBack i) (nSync := syncP i)
      (capR := (withdrawalMaxEffectiveBalance preset F vR).toNat)
      (capZ := (withdrawalMaxEffectiveBalance preset F vZ).toNat) (capP := cap i)
      (minAct := preset.MIN_ACTIVATION_BALANCE.toNat) upd balChain upI blocksI convI actI
    rw [depZero] at one
    have capRle : vR.effectiveBalance.toNat ≤ (withdrawalMaxEffectiveBalance preset F vR).toNat :=
      UInt64.le_iff_toNat_le.mp (cappedR vR (Array.mem_of_getElem? readR))
    refine ⟨?_, fun absent => ?_, fun present => ?_⟩
    · have := capLe vZ
      have := capLe vR
      dsimp only at upd
      rw [effR] at upd
      apply Nat.sub_le_sub_right
      rcases upd with low | ⟨-, -, high⟩ <;> omega
    · have nondebited := offDebited (UInt64.ofNat i) absent
      rw [idx] at nondebited
      obtain ⟨later, readP, sameCap⟩ :=
        capsKept (UInt64.ofNat i) vR absent (by rw [idx]; exact readR)
      rw [idx] at readP
      have capEq : (withdrawalMaxEffectiveBalance preset F vR).toNat = cap i := by
        simp only [cap, validator, state, readP, Option.map_some, Option.getD_some]
        rw [sameCap]
      have bound := one.1 nondebited capEq
      rw [crossEq, creditEq]
      simp only [Nat.zero_add, Nat.add_zero] at bound ⊢
      exact bound
    · have debitedI : effective i < (withdrawalMaxEffectiveBalance preset F vR).toNat →
          actualBalanceAt ⟨F, r⟩ i ≤ effective i + preset.upwardBand := by
        intro below
        obtain ⟨balance, readBal⟩ : ∃ b, r.balances.data[i]? = some b :=
          ⟨_, Array.getElem?_eq_getElem (by rw [invR.balancesMatch]; exact inside)⟩
        have hys := hysteresis.up i vR balance readR readBal
          (UInt64.lt_iff_toNat_lt.mpr (by rw [← effR]; exact below))
        simp only [actualBalanceAt, readBal, Option.map_some, Option.getD_some]
        rw [effR]
        exact hys
      have bound := one.2 debitedI
      rw [creditEq]
      simp only [Nat.zero_add, Nat.add_zero] at bound ⊢
      exact bound
  -- The recipients of the proposer credits fit the proposers.
  have inKeys : ∀ i, 0 < pc (UInt64.ofNat i) → UInt64.ofNat i ∈ proposerKeys := by
    intro i positive
    by_contra absent
    rw [pcOff _ absent] at positive
    exact Nat.lt_irrefl 0 positive
  have recipsCard : (proposerKeys.image UInt64.toNat).card ≤ proposers := by
    have card := Finset.card_image_le (s := proposerKeys) (f := UInt64.toNat)
    have blocksBound : proposerKeys.card ≤ blocksZ := propCard.trans (by split <;> omega)
    simp only [proposers, altair, ↓reduceIte]
    simp only [blocksZ] at blocksBound
    omega
  -- The validators slashed on the branch of `y` are among those that `P` can slash.
  have farE : e.toNat < FAR_FUTURE_EPOCH.toNat := by
    have farNat : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
    omega
  have wbLe : (∑ v ∈ slashedNow, effectiveZ v.toNat) / pZ.WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      whistleblower := by
    apply Nat.div_le_div_right
    exact slashableBudget toZ tailP zEpoch callEpoch (he ▸ UInt64.lt_iff_toNat_lt.mpr farE)
      invP.exitsOrdered wdP slashedNow fun v mem => (slashedFacts v mem).2.2
  -- The proposer credits of the upcoming validators are among those of the credited keys.
  have pcSum : ∑ i ∈ positions with upcoming i, pc (UInt64.ofNat i) ≤
      ∑ v ∈ creditedKeys, pc v := by
    rw [← Finset.sum_image (f := pc) (fun a member b member' same => by
      have ia := toIdx a (insideU a (Finset.mem_filter.mp member).2)
      have ib := toIdx b (insideU b (Finset.mem_filter.mp member').2)
      rw [← ia, ← ib, same])]
    apply Finset.sum_le_sum_of_ne_zero
    intro v _ nonzero
    rw [credSplit]
    apply Finset.mem_union_left
    by_contra absent
    exact nonzero (pcOff v absent)
  -- The transfers of the upcoming validators.
  have transferLe : ∑ i ∈ positions with upcoming i,
      (pc (UInt64.ofNat i) + (pd i + cs i)) ≤ transfers := by
    simp only [Finset.sum_add_distrib]
    have pcBound := pcSum.trans pcSlashed
    rw [recentZeq, syncProposerZeq] at pcBound
    have := wbLe
    simp only [transfers, proposerCredit]
    omega
  -- Put the rises together.
  have eachSum : ∀ i ∈ positions.filter (fun i => upcoming i = true), i ∉ (∅ : Finset ℕ) →
      effectiveAt y i - effective i ≤ cross i +
        (if i ∈ (positions.filter (fun i => upcoming i = true)).filter
            (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i))
          then preset.upwardBand else 0) +
        (if i ∈ debitedKeys.image UInt64.toNat then preset.upwardBand + creditMax else 0) +
        (pc (UInt64.ofNat i) + (pd i + cs i)) := by
    intro i memberU _
    obtain ⟨member, up⟩ := Finset.mem_filter.mp memberU
    have idx := toIdx i (insideU i up)
    obtain ⟨-, offBound, onBound⟩ := each i member up
    by_cases debitedI : UInt64.ofNat i ∈ debitedKeys
    · have inD : i ∈ debitedKeys.image UInt64.toNat := Finset.mem_image.mpr ⟨_, debitedI, idx⟩
      have creditLe : credit i ≤ creditMax := by
        have := Finset.le_sup (f := fun i => if upcoming i = true then credit i else 0) member
        simp only [up, ↓reduceIte] at this
        exact this
      have := onBound debitedI
      simp only [inD, ↓reduceIte]
      split <;> omega
    · have := offBound debitedI
      by_cases zero : pc (UInt64.ofNat i) + (pd i + cs i) = 0
      · simp only [zero, Nat.add_zero, ↓reduceIte] at this
        split <;> split <;> omega
      · have inA : i ∈ (positions.filter (fun i => upcoming i = true)).filter
            (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i)) :=
          Finset.mem_filter.mpr ⟨memberU, Nat.pos_of_ne_zero zero⟩
        simp only [zero, ↓reduceIte, inA] at this ⊢
        split <;> omega
  have sumBound := rise_sum (capMax := capMax) eachSum (fun _ _ absent => absurd absent nofun)
  -- The recipients of transfers and the debited validators.
  have cardA : (positions.filter (fun i => upcoming i = true) ∩
      (positions.filter (fun i => upcoming i = true)).filter
        (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i))).card ≤ recipients := by
    have sub : positions.filter (fun i => upcoming i = true) ∩
        (positions.filter (fun i => upcoming i = true)).filter
          (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i)) ⊆
        proposerKeys.image UInt64.toNat ∪ pdKeys ∪ csKeys := by
      intro i member
      obtain ⟨memberU, memberA⟩ := Finset.mem_inter.mp member
      obtain ⟨member', up⟩ := Finset.mem_filter.mp memberU
      have positive := (Finset.mem_filter.mp memberA).2
      simp only [Finset.mem_union]
      by_cases first : 0 < pc (UInt64.ofNat i)
      · exact .inl (.inl (Finset.mem_image.mpr ⟨_, inKeys i first, toIdx i (insideU i up)⟩))
      · by_cases second : 0 < pd i
        · left; right
          by_contra absent
          rw [pdOff i absent] at second
          exact Nat.lt_irrefl 0 second
        · right
          by_contra absent
          rw [csOff i absent] at positive
          omega
    refine (Finset.card_le_card sub).trans ?_
    have union := Finset.card_union_le (proposerKeys.image UInt64.toNat ∪ pdKeys) csKeys
    have union' := Finset.card_union_le (proposerKeys.image UInt64.toNat) pdKeys
    simp only [recipients, depositRecipients, electra, ↓reduceIte]
    omega
  have cardD : (positions.filter (fun i => upcoming i = true) ∩
      debitedKeys.image UInt64.toNat).card ≤ debited :=
    (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_image_le.trans debitedCard)
  refine le_min ?_ ?_
  · exact Finset.sum_le_sum fun i memberU =>
      (each i (Finset.mem_filter.mp memberU).1 (Finset.mem_filter.mp memberU).2).1
  · refine sumBound.trans ?_
    rw [crossingEq]
    have one := Nat.mul_le_mul_right preset.upwardBand cardA
    have two := Nat.mul_le_mul_right preset.upwardBand cardD
    have three := Nat.mul_le_mul_right creditMax cardD
    simp only [Finset.inter_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
    rw [Nat.mul_add, Nat.add_mul]
    omega

/-- Price the base rewards of the previous and current active validators on either branch. -/
private theorem recentBaseAcross {R P z : ForkedBeaconState preset} (toZ : Run config checks R z)
    (toP : Run config checks R P) (ez : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (ep : getCurrentEpoch P.state = getCurrentEpoch R.state) (within : R.state.RegistryWithinLimit)
    {t : Gwei} (total : getTotalActiveBalance P.state = .ok t) :
    let budget (x : ForkedBeaconState preset) := ∑ i ∈ (Finset.range x.state.validators.data.size)
      with (isActiveAt x.state (getPreviousEpoch x.state) i ||
        isActiveAt x.state (getCurrentEpoch x.state) i),
      ((getBaseReward x.state ((getTotalActiveBalance x.state).toOption.getD 0)
        i.toUInt64).toOption.getD 0).toNat
    budget z ≤ budget P := by
  intro budget
  have sets {x} (run : Run config checks R x)
      (ex : getCurrentEpoch x.state = getCurrentEpoch R.state) :
      ((Finset.range x.state.validators.data.size).filter (fun i =>
        (isActiveAt x.state (getPreviousEpoch x.state) i ||
          isActiveAt x.state (getCurrentEpoch x.state) i) = true)) =
      ((Finset.range R.state.validators.data.size).filter (fun i =>
        (isActiveAt R.state (getPreviousEpoch R.state) i ||
          isActiveAt R.state (getCurrentEpoch R.state) i) = true)) := by
    have prev : getPreviousEpoch x.state = getPreviousEpoch R.state :=
      congrArg (saturatingSub · 1) ex
    simp only [Bool.or_eq_true, Finset.filter_or, ex, prev]
    rw [activeFilter_eq (activeKept_of_chainSteps run.chainSteps _
      (UInt64.le_trans (getPreviousEpoch_le _) (getCurrentEpoch_le_activityFixedEpoch _)))
      run.registryLifecycle.size_le, activeFilter_eq (activeKept_of_chainSteps run.chainSteps _
        (getCurrentEpoch_le_activityFixedEpoch _)) run.registryLifecycle.size_le]
  have tz := (toZ.totalActiveBalance_of_same_epoch ez).trans
    ((toP.totalActiveBalance_of_same_epoch ep).symm.trans total)
  dsimp only [budget]
  rw [sets toZ ez, sets toP ep]
  apply Finset.sum_le_sum
  intro i mem
  have old := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
  have cast := toNat_toUInt64_of_lt within old
  simp only [tz, Except.toOption, Option.getD_some]
  cases read : getBaseReward z.state t i.toUInt64 with
  | error err => exact Nat.zero_le _
  | ok b =>
    change b.toNat ≤ ((getBaseReward P.state ((getTotalActiveBalance P.state).toOption.getD 0)
      i.toUInt64).toOption.getD 0).toNat
    rw [baseRewardAtJustification toZ toP ez ep rfl rfl (v := i.toUInt64) (by rwa [cast]) tz read]
    exact le_rfl

/-- Bound the rise of next-epoch active validators from `P` to the other branch at the same fork.

A legacy deposit can exceed the cap; only the recipient's effective rise is capped. -/
theorem effectiveRise_le_beforeElectra {g R P y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g R)
    (tailP : Run config checks R P) (tailS : Run config checks R y) (caps : CapOrder preset)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (up : ∀ (i : Nat) (v : Validator) (b : Gwei), R.state.validators.data[i]? = some v →
      R.state.balances.data[i]? = some b →
      v.effectiveBalance < withdrawalMaxEffectiveBalance preset R.fork v →
      b.toNat ≤ v.effectiveBalance.toNat + preset.upwardBand)
    (_increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) (early : P.fork < .pectra)
    (fixed : y.fork = P.fork) (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    {t : Gwei} (pulled : getTotalActiveBalance P.state = .ok t)
    {n : Nat} (debitedKeys : Finset ValidatorIndex) :
    let state := P.state
    let epoch := getCurrentEpoch state
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let slots := preset.SLOTS_PER_EPOCH.toNat
    let p := parameters preset P.fork
    let positions := Finset.range state.validators.data.size
    let validator (i : ℕ) := state.validators.data[i]?
    let effective (i : ℕ) := balanceAt state i
    let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
    let cap (i : ℕ) :=
      ((validator i).map fun v => (withdrawalMaxEffectiveBalance preset P.fork v).toNat).getD 0
    let capMax := if .pectra ≤ P.fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
      else preset.MAX_EFFECTIVE_BALANCE.toNat
    let current (i : ℕ) := isActiveAt state epoch i
    let upcoming (i : ℕ) := isActiveAt state (epoch + 1) i
    let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
    let recent (i : ℕ) := before i || current i
    let slashed (i : ℕ) := ((validator i).map (·.slashed)).getD false
    let totalGwei := (getTotalActiveBalance state).toOption.getD 0
    let total := totalGwei.toNat
    let base (i : ℕ) := ((getBaseReward state totalGwei (UInt64.ofNat i)).toOption.getD 0).toNat
    let num := max 1 ((∑ i ∈ positions with before i, effective i) / inc)
    let den := max 1 (total / inc)
    let flagWeight := (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
    let seatReward := if .altair ≤ P.fork then ((syncParticipantReward state).toOption.getD 0).toNat
      else 0
    let seats (i : ℕ) := if altair : .altair ≤ P.fork then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let depositChurn := ((depositChurnLimit config state).toOption.getD 0).toNat
    let credit (i : ℕ) :=
      (if .altair ≤ P.fork then base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den)
       else 3 * (base i * max num den / den) + base i) + slots * sync i
    let syncProposer := if .altair ≤ P.fork then
        slots * preset.SYNC_COMMITTEE_SIZE.toNat *
          ((syncProposerReward (UInt64.ofNat seatReward)).toOption.getD 0).toNat
      else 0
    let proposerCredit := (∑ i ∈ positions with recent i, base i) + syncProposer
    let whistleblower := (∑ i ∈ positions with (validator i).any (fun v =>
        v.activationEpoch ≤ epoch && epoch < v.withdrawableEpoch), effective i) /
      p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
    let depositCredit := if electra : .pectra ≤ P.fork then
        (state.depositBalanceToConsume electra).toNat + depositChurn else 0
    let due := if electra : .pectra ≤ P.fork then
        (state.pendingConsolidations electra).data.toList.filter fun c =>
          ((validator c.sourceIndex.toNat).map fun v =>
            v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
      else []
    let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
    let proposers := if .altair ≤ P.fork then slots else 2 * slots
    let depositRecipients := if .pectra ≤ P.fork then preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
      else slots * preset.MAX_DEPOSITS.toNat
    let recipients := (if .pectra ≤ P.fork then depositRecipients else 0) + due.length + proposers
    let debited := ((if .shapella ≤ P.fork then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat else 0) +
      (if .pectra ≤ P.fork then preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat else 0)) * n
    let transfers := depositCredit + dueStake + proposerCredit + whistleblower
    let depositGain := if .pectra ≤ P.fork then 0 else depositRecipients * capMax
    let slashBack (i : ℕ) :=
      if slashed i then effective i / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0
    let syncP (i : ℕ) := n * sync i
    let creditMax := positions.sup fun i => if upcoming i then credit i else 0
    let crossing := ∑ i ∈ positions with upcoming i,
      if effective i < cap i then
        (let top := actual i + slashBack i + syncP i + credit i
         if effective i + preset.upwardBand < top then top - effective i else 0)
      -- A validator at its cap rises only after a conversion, and then by at most its credits.
      --
      -- A conversion is a change of credentials.
      else (if preset.upwardBand < credit i then credit i else 0)
    let headroom := ∑ i ∈ positions with upcoming i, (capMax - effective i)
    debitedKeys.card ≤ debited →
    (∀ v, v ∉ debitedKeys → actualBalanceAt R v.toNat ≤
      actualBalanceAt P v.toNat + slashBack v.toNat + syncP v.toNat) →
    ∑ i ∈ positions with upcoming i, (effectiveAt y i - effective i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand +
        debited * creditMax + transfers + depositGain) := by
  intro state epoch inc slots p positions validator effective actual cap capMax current upcoming
    before recent slashed totalGwei total base num den flagWeight seatReward seats sync
    depositChurn credit syncProposer proposerCredit whistleblower depositCredit due dueStake
    proposers depositRecipients recipients debited transfers depositGain slashBack syncP creditMax
    crossing headroom debitedCard offDebited
  obtain ⟨z, z', toZ, edge, post, ez, ey⟩ := tailS.split_next next
  have rp := tailP.fork_eq_of_same_epoch callEpoch
  have rz := toZ.fork_eq_of_same_epoch ez
  have zp := rz.trans rp.symm
  have earlyZ := zp ▸ early
  have fz := (post.fork_eq_of_same_epoch ey.symm).symm.trans (fixed.trans zp.symm)
  have nz : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1 := by
    rw [ey, ez]; exact next
  have within := R.state.registryWithinLimit_of_lt (rp ▸ Nat.lt_trans early (by decide))
  have ir := history.invariant genesis.invariant
  have bc := toZ.balanceCorrections_beforeElectra earlyZ ez ir.balancesMatch ir.exitsOrdered
  extract_lets sz pz positionsZ validatorZ effectiveZ currentZ beforeZ recentZ slashedZ totalZ
    baseZ seatRewardZ seatsZ syncZ syncProposerZ proposerCreditZ whistleblowerZ slashBackZ
    blocksZ debitedZ blockDepositsZ creditedZ at bc
  obtain ⟨_, credited, pc, dep, marked, propKeys, depKeys, _, _, _, branch, zeroOff, _, _,
    slashedFacts, paid, _, _, propCard, depCard, pcOff, depOff, _, _, _, _, phase⟩ := bc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wdP, _⟩ :=
    tailP.balanceCorrections_beforeElectra early callEpoch ir.balancesMatch ir.exitsOrdered
  have slotsPos : 0 < slots := by
    by_contra! h
    have a := getCurrentEpoch_toNat y.state
    have b := getCurrentEpoch_toNat R.state
    dsimp only [slots] at h
    rw [Nat.eq_zero_of_le_zero h, Nat.div_zero] at a b; omega
  have blockCap : blocksZ ≤ slots := by
    simpa only [ez, Nat.add_sub_cancel_left, Nat.one_mul] using toZ.blockCount_le_epochs slotsPos
  have far : getCurrentEpoch R.state < FAR_FUTURE_EPOCH := by
    apply UInt64.lt_iff_toNat_lt.mpr
    have small := (getCurrentEpoch y.state).toNat_lt
    change _ < 18446744073709551615; omega
  have wb : (∑ i ∈ marked, effectiveZ i.toNat) / pz.WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      whistleblower := by
    have budget := slashableBudget toZ tailP ez callEpoch far
      ((history.append tailP).invariant genesis.invariant).exitsOrdered wdP marked
      (fun i m => (slashedFacts i m).2.2)
    dsimp only [pz]; rw [zp]; exact Nat.div_le_div_right budget
  let flag i := if .altair ≤ P.fork then
    base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den)
    else 3 * (base i * max num den / den) + base i
  have syncReward : syncParticipantReward z.state = syncParticipantReward P.state := by
    unfold syncParticipantReward
    rw [toZ.totalActiveBalance_of_same_epoch ez, tailP.totalActiveBalance_of_same_epoch callEpoch]
  have syncPay : syncProposerZ = syncProposer := by
    simp only [syncProposerZ, syncProposer, seatRewardZ, sz, seatReward, state, syncReward, zp]
  obtain ⟨W, extra, A, members, card, budget, balance, update⟩ : ∃ (W : BeaconState preset z.fork)
      (extra : ValidatorIndex → Nat) (A : Finset ValidatorIndex),
      (∀ w, w ∈ A ↔ 0 < pc w + extra w) ∧ A.card ≤ proposers ∧
      (∑ w ∈ A, (pc w + extra w)) ≤ proposerCredit + whistleblower ∧
      (∀ j, j < R.state.validators.data.size → actualBalanceAt ⟨z.fork, W⟩ j ≤
        actualBalanceAt z j + flag j + extra j.toUInt64) ∧
      ∀ i v, z.state.validators.data[i]? = some v → effectiveAt z' i ≤ effectiveAt z i ∨
        (effectiveAt z i + preset.upwardBand < actualBalanceAt ⟨z.fork, W⟩ i ∧
          effectiveAt z' i ≤ actualBalanceAt ⟨z.fork, W⟩ i ∧
          effectiveAt z' i ≤ preset.MAX_EFFECTIVE_BALANCE.toNat) := by
    by_cases empty : .altair ≤ z.fork ∨ getCurrentEpoch z.state = GENESIS_EPOCH
    · obtain ⟨W, balance, update⟩ := crossingWithoutInclusions toZ tailP ez callEpoch edge nz fz
        earlyZ empty pulled
      let A := propKeys.filter (fun w => 0 < pc w)
      refine ⟨W, 0, A, ?_, ?_, ?_, ?_, update⟩
      · intro w
        simp only [A, Finset.mem_filter, Pi.zero_apply, Nat.add_zero, and_iff_right_iff_imp]
        intro pos; by_contra h; rw [pcOff w h] at pos; omega
      · have count : propKeys.card ≤ blocksZ := propCard.trans (by split <;> omega)
        apply (Finset.card_filter_le _ _).trans (count.trans (blockCap.trans ?_))
        dsimp only [proposers]; split <;> omega
      · have le : ∑ w ∈ A, pc w ≤ ∑ w ∈ credited, pc w :=
          Finset.sum_le_sum_of_ne_zero fun w _ nonzero => by
            by_contra h; exact nonzero (zeroOff w h).1
        have recentBound : ∑ i ∈ positionsZ with recentZ i, baseZ i ≤
            ∑ i ∈ positions with recent i, base i :=
          recentBaseAcross toZ tailP ez callEpoch within pulled
        simp only [Pi.zero_apply, Nat.add_zero, proposerCredit]
        rw [syncPay] at paid; omega
      · intro j old
        simpa only [Pi.zero_apply, Nat.add_zero, flag, base, total, den, num, totalGwei,
          before, positions, state, inc, flagWeight, effective, balanceAt, effectiveAt,
          Nat.toUInt64_eq, pulled, Except.toOption, Option.getD_some] using balance j old
    · have a : ¬ .altair ≤ P.fork := zp ▸ fun h => empty (.inl h)
      have h := Nat.lt_of_not_le (fun h => empty (.inl h))
      obtain ⟨W, extra, A, members, card, budget, balance, update⟩ :=
        crossingInclusions genesis history toZ tailP ez callEpoch edge nz fz h
          (fun eq => empty (.inr eq)) slotsPos credited pc (fun w off => (zeroOff w off).1)
          ((phase h).2.trans wb) (phase h).1
      refine ⟨W, extra, A, members, by simpa only [proposers, a, ↓reduceIte] using card,
        budget.trans ?_, ?_, update⟩
      · have sub : positions.filter (fun i => before i = true) ⊆
            positions.filter (fun i => recent i = true) := by
          intro i mem
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,
            by simp only [recent, (Finset.mem_filter.mp mem).2, Bool.true_or]⟩
        exact Nat.add_le_add_right
          ((Finset.sum_le_sum_of_subset sub).trans (Nat.le_add_right _ _)) _
      · intro j old
        simpa only [flag, a, ↓reduceIte, base, total, den, num, totalGwei, before, positions,
          state, inc, effective, balanceAt, effectiveAt, Nat.toUInt64_eq, Nat.add_assoc]
          using balance j old

  -- Only old validators can already be active in the next epoch on the pulled branch.
  have nextFixed : epoch + 1 ≤ activityFixedEpoch R.state := by
    have small := (getCurrentEpoch y.state).toNat_lt
    change getCurrentEpoch P.state + 1 ≤ _
    rw [callEpoch, UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, UInt64.toNat_add,
      UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  let U := positions.filter (fun i => upcoming i = true)
  have old {i} (mem : i ∈ U) : i < R.state.validators.data.size := by
    have a : isActiveAt P.state (epoch + 1) i = true := (Finset.mem_filter.mp mem).2
    rw [activeKept_of_chainSteps tailP.chainSteps _ nextFixed] at a
    obtain ⟨_, read, _⟩ := isActiveAt_eq_true_iff.mp a
    exact (Array.getElem?_eq_some_iff.mp read).1
  let cross i := if effective i < cap i then
    (if effective i + preset.upwardBand < actual i + slashBack i + syncP i + credit i then
      actual i + slashBack i + syncP i + credit i - effective i else 0)
    else (if preset.upwardBand < credit i then credit i else 0)
  let transfer i := pc (Nat.toUInt64 i) + extra i.toUInt64
  have notP : ¬ .pectra ≤ P.fork := Nat.not_le_of_lt early
  have each {i} (mem : i ∈ U) : effectiveAt y i - effective i ≤ capMax - effective i ∧
      (i ∉ depKeys.image UInt64.toNat → effectiveAt y i - effective i ≤ cross i +
        (if i ∈ A.image UInt64.toNat then preset.upwardBand else 0) +
        (if i ∈ debitedKeys.image UInt64.toNat then preset.upwardBand + creditMax else 0) +
        transfer i) := by
    have inside := old mem
    have cast := toNat_toUInt64_of_lt within inside
    have iz := inside.trans_le toZ.registryLifecycle.size_le
    have ip := inside.trans_le tailP.registryLifecycle.size_le
    have readR := Array.getElem?_eq_getElem (xs := R.state.validators.data) inside
    have readZ := Array.getElem?_eq_getElem (xs := z.state.validators.data) iz
    have readP := Array.getElem?_eq_getElem (xs := P.state.validators.data) ip
    have eff : effective i = effectiveAt R i := tailP.effectiveKept_of_same_epoch callEpoch i inside
    have ezp : effectiveAt z i = effective i :=
      (toZ.effectiveKept_of_same_epoch ez i inside).trans eff.symm
    have eyp := post.effectiveKept_of_same_epoch ey.symm i
      (iz.trans_le (Run.nil.snoc (.slot edge)).registryLifecycle.size_le)
    have upd := update i _ readZ
    rw [← eyp, ezp] at upd
    have maxR := history.effectiveBalance_capped genesis caps _ (Array.mem_of_getElem? readR)
    have capE : effective i ≤ capMax := by
      simpa only [eff, effectiveAt, readR, Option.map_some, Option.getD_some, capMax, notP,
        ↓reduceIte, withdrawalMaxEffectiveBalance, ← rp] using UInt64.le_iff_toNat_le.mp maxR
    have capI : cap i = capMax := by
      simp only [cap, capMax, validator, state, readP, Option.map_some, Option.getD_some,
        withdrawalMaxEffectiveBalance, notP, ↓reduceIte]
    have capM : capMax = preset.MAX_EFFECTIVE_BALANCE.toNat := ite_eq_right notP
    refine ⟨Nat.sub_le_sub_right ((upd.elim (fun h => h.trans capE) fun h => capM ▸ h.2.2)) _, ?_⟩
    intro absent
    have noDep : dep i.toUInt64 = 0 :=
      depOff _ (fun h => absent (Finset.mem_image.mpr ⟨_, h, cast⟩))
    have bought := branch i.toUInt64
    rw [cast, noDep, Nat.add_zero] at bought
    have syncEq : syncZ i = sync i := by
      by_cases a : .altair ≤ P.fork
      · have az : .altair ≤ z.fork := zp ▸ a
        simpa only [syncZ, sync, seatsZ, seats, seatRewardZ, seatReward, sz, state, validator,
          a, az, ↓reduceDIte, ↓reduceIte, syncSeats] using
          syncPriceAcross tailP toZ callEpoch ez az a readR
      · have az : ¬ .altair ≤ z.fork := zp ▸ a
        simp only [syncZ, sync, seatsZ, seats, az, a, ↓reduceDIte, Nat.zero_mul]
    rw [syncEq] at bought
    have bounds := rise_one (aP := actual i) (capR := capMax) (capP := cap i) (capZ := capMax)
      (dep := 0) (minAct := 0) (slashBack := slashBack i) (nSync := syncP i)
      (capM ▸ upd) (balance i inside) (by simpa only [Nat.add_zero] using bought)
      (Nat.mul_le_mul_right (sync i) blockCap) (fun ne => (ne rfl).elim) (fun _ _ => Nat.zero_le _)
    have onOrOff (S : Finset ValidatorIndex) : i ∈ S.image UInt64.toNat ↔ i.toUInt64 ∈ S := by
      refine ⟨fun h => ?_, fun h => Finset.mem_image.mpr ⟨_, h, cast⟩⟩
      obtain ⟨w, m, eq⟩ := Finset.mem_image.mp h
      exact (UInt64.toNat_inj.mp (eq.trans cast.symm)) ▸ m
    have cEq : credit i = flag i + slots * sync i := rfl
    by_cases debit : i.toUInt64 ∈ debitedKeys
    · have hys : effective i < capMax → actualBalanceAt R i ≤ effective i + preset.upwardBand := by
        intro below
        have readB := Array.getElem?_eq_getElem (xs := R.state.balances.data) (i := i)
          (by rw [ir.balancesMatch]; exact inside)
        rw [eff] at below ⊢
        simp only [effectiveAt, readR, Option.map_some, Option.getD_some] at below ⊢
        have h := up _ _ _ readR readB (UInt64.lt_iff_toNat_lt.mpr
          (by simpa only [withdrawalMaxEffectiveBalance, ← rp, notP, ↓reduceIte, capM] using below))
        simpa only [actualBalanceAt, readB, Option.map_some, Option.getD_some] using h
      have h := bounds.2 hys
      have creditLe := Finset.le_sup (f := fun i => if upcoming i then credit i else 0)
        (Finset.mem_filter.mp mem).1
      rw [ite_eq_left (Finset.mem_filter.mp mem).2] at creditLe
      change credit i ≤ creditMax at creditLe
      simp only [Nat.add_zero, ← cEq] at h
      rw [ite_eq_left ((onOrOff debitedKeys).mpr debit)]
      change _ ≤ preset.upwardBand + credit i + transfer i at h
      exact h.trans (Nat.add_le_add_right ((Nat.add_le_add_left creditLe _).trans
        (Nat.le_add_left _ _)) _)
    · have off := offDebited _ debit
      rw [cast] at off
      have h := bounds.1 off capI.symm
      change _ ≤ cross i + (if transfer i + 0 = 0 then 0 else preset.upwardBand) +
        transfer i + 0 at h
      rw [ite_eq_right (fun m => debit ((onOrOff _).mp m)), Nat.add_zero]
      simp only [Nat.add_zero] at h
      by_cases zero : transfer i = 0
      · rw [ite_eq_left zero, Nat.add_zero] at h
        exact h.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)
      · have m := (members _).mpr (Nat.pos_of_ne_zero zero)
        rw [ite_eq_left ((onOrOff A).mpr m)]
        rwa [ite_eq_right zero] at h
  have head : ∑ i ∈ U, (effectiveAt y i - effective i) ≤ headroom :=
    Finset.sum_le_sum fun i m => (each m).1
  refine le_min head ?_
  have sum := rise_sum (band := preset.upwardBand) (capMax := capMax)
    (fun i (m : i ∈ U) => (each m).2) (fun i m _ => ((each m).1.trans (Nat.sub_le _ _)))
  have cA := (Finset.card_le_card (Finset.inter_subset_right (s₁ := U)
    (s₂ := A.image UInt64.toNat))).trans (Finset.card_image_le.trans card)
  have cD := (Finset.card_le_card (Finset.inter_subset_right (s₁ := U)
    (s₂ := debitedKeys.image UInt64.toNat))).trans (Finset.card_image_le.trans debitedCard)
  have capB : depKeys.card ≤ depositRecipients := by
    have bg : z.fork < .hegota := Nat.lt_trans earlyZ (by decide)
    have nz : ¬ .pectra ≤ z.fork := Nat.not_le_of_lt earlyZ
    simp only [blockDepositsZ, bg, ↓reduceDIte, nz, ↓reduceIte] at depCard
    simp only [depositRecipients, notP, ↓reduceIte]
    exact (depCard.trans (Nat.min_le_left _ _)).trans
      ((Nat.mul_le_mul_left _ blockCap).trans_eq (Nat.mul_comm _ _))
  have cB := (Finset.card_le_card (Finset.inter_subset_right (s₁ := U)
    (s₂ := depKeys.image UInt64.toNat))).trans (Finset.card_image_le.trans capB)
  have paidU : ∑ i ∈ U, transfer i ≤ ∑ w ∈ A, (pc w + extra w) := by
    rw [← Finset.sum_image (f := fun w => pc w + extra w) (g := Nat.toUInt64)
      (fun a ma b mb eq => by
        rw [← toNat_toUInt64_of_lt within (old ma), ← toNat_toUInt64_of_lt within (old mb), eq])]
    apply Finset.sum_le_sum_of_ne_zero
    intro w _ pos; exact (members w).mpr (Nat.pos_of_ne_zero pos)
  have cover : proposerCredit + whistleblower ≤ transfers := by dsimp only [transfers]; omega
  have c := paidU.trans (budget.trans cover)
  have count : proposers ≤ recipients := by dsimp only [recipients]; omega
  have a := Nat.mul_le_mul_right preset.upwardBand (cA.trans count)
  have b := Nat.mul_le_mul_right preset.upwardBand cD
  have d := Nat.mul_le_mul_right creditMax cD
  have e := Nat.mul_le_mul_right capMax cB
  apply sum.trans
  have crossEq : crossing = ∑ i ∈ U, cross i := rfl
  rw [crossEq]
  simp only [depositGain, notP, ↓reduceIte, Nat.add_mul, Nat.mul_add]
  omega

end EthLib.Consensus
