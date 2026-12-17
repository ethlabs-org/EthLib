module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Totality.Upgrades
public import EthLib.Consensus.Proofs.Transition.UpgradePqTotality
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeTotal
public import EthLib.Consensus.Proofs.Transition.UpgradeAttestingSetsTotal
public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.UpgradeAttestingSets
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: each upgrade to the next fork succeeds under its conditions

The upgrade from each fork to the next has a totality theorem under its own conditions.

The upgrades due at a slot then succeed when a property of states holds at the start.

Before Altair, a run of slots that ends two epochs later clears the pending attestations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Each index that a fold of insertions holds is in the start or is the key of an item. -/
private theorem mem_foldl_insert {α : Type} (key : α → Nat) :
    ∀ (items : List α) (start : Std.TreeSet Nat) (k : Nat),
      k ∈ items.foldl (fun (s : Std.TreeSet Nat) x => s.insert (key x)) start →
        k ∈ start ∨ ∃ x ∈ items, key x = k
  | [], _, _, member => .inl member
  | x :: rest, start, k, member => by
    rcases mem_foldl_insert key rest (start.insert (key x)) k member with old | ⟨y, inRest, rfl⟩
    · rcases Std.TreeSet.mem_insert.mp old with same | old
      · exact .inr ⟨x, List.mem_cons_self, Std.LawfulEqCmp.eq_of_compare same⟩
      · exact .inl old
    · exact .inr ⟨y, List.mem_cons_of_mem _ inRest, rfl⟩

/-- A bind in `Except` succeeds when its first step does and every continuation does. -/
private theorem exists_ok_bind {α β ε : Type} {x : Except ε α} {g : α → Except ε β}
    (first : ∃ a, x = .ok a) (rest : ∀ a, ∃ b, g a = .ok b) : ∃ b, (x >>= g) = .ok b := by
  obtain ⟨a, rfl⟩ := first
  exact rest a

/-- A map over a vector succeeds when the function succeeds on every entry. -/
private theorem vector_mapM_exists_ok {α β ε : Type} {n : Nat} {f : α → Except ε β}
    {xs : Vector α n} (each : ∀ x ∈ xs.toArray, ∃ y, f x = .ok y) :
    ∃ ys, xs.mapM f = .ok ys := by
  cases mapped : xs.mapM f with
  | ok ys => exact ⟨ys, rfl⟩
  | error e =>
    have onArray : Vector.toArray <$> xs.mapM f = xs.toArray.mapM f := Vector.toArray_mapM
    rw [mapped] at onArray
    exact absurd onArray.symm (array_mapM_ne_error each)

/-- The pending payments of the upgrade are computed when each nonzero payment names a builder. -/
theorem computeBuilderPendingPayments_exists_ok {pre : BeaconState preset .hegota}
    (named : ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size) :
    ∃ payments, computeBuilderPendingPayments pre = .ok payments := by
  unfold computeBuilderPendingPayments
  refine exists_ok_bind (vector_mapM_exists_ok fun payment member => ?_) fun _ => ⟨_, rfl⟩
  by_cases zero : payment.withdrawal.amount = 0
  · simp [zero, pure, Except.pure]
  · have inside := named payment member zero
    simp [zero, paymentBuilder, Array.getElem?_eq_getElem inside, bind, Except.bind, pure,
      Except.pure]
    split <;> exact ⟨_, rfl⟩

/-- The pending withdrawals of the upgrade are computed when:

each nonzero payment names a builder, and the payment quorum of the Heze state is computed. -/
theorem computeBuilderPendingWithdrawals_exists_ok {pre : BeaconState preset .hegota}
    (named : ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size)
    (quorum : ∃ q, getBuilderPaymentQuorumThreshold pre = .ok q) :
    ∃ withdrawals, computeBuilderPendingWithdrawals pre = .ok withdrawals := by
  obtain ⟨q, quorumOk⟩ := quorum
  unfold computeBuilderPendingWithdrawals
  refine exists_ok_bind ⟨q, by simp [liftAccessor, quorumOk, Except.mapError]⟩ fun _ => ?_
  refine exists_ok_bind (filterMapM_ok_of_forall fun payment member => ?_) fun _ => ⟨_, rfl⟩
  by_cases zero : payment.withdrawal.amount = 0
  · simp [zero, pure, Except.pure]
  · have inside := named payment (by simpa using member) zero
    simp [zero, paymentBuilder, Array.getElem?_eq_getElem inside, bind, Except.bind, pure,
      Except.pure]

/-- From PQ, the consolidation churn of a state is computed when:

- the attesting set of the current epoch is held, with its members in the registry;
- the registry fits 64-bit indices;
- the effective balances sum below `2^64`;
- the consolidation churn quotient is positive.

It reads the total active balance, which from PQ is that of the current attesting set.

`PqDeposits.consolidationChurn_total` states the same with the registry within its limit. -/
theorem consolidationChurn_exists_ok_of_held {state : BeaconState preset .pq}
    (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (small : state.validators.data.size ≤ 2 ^ 64)
    (summed : effectiveBalanceSum state < 2 ^ 64)
    (inRange : AttestingSetsInRange state)
    (held : AttestingSetHeld state (getCurrentEpoch state)) :
    ∃ churn, getConsolidationChurnLimit config state = .ok churn := by
  have inside : ∀ i ∈ getActiveValidatorIndices state (getCurrentEpoch state),
      i.toNat < state.validators.data.size :=
    fun i member => lt_size_of_mem_getActiveValidatorIndices inRange member
  -- The marked sum is at most the sum over the whole registry.
  have marked : sumMarked state.validators.data (markIndices state.validators.data.size
      (getActiveValidatorIndices state (getCurrentEpoch state))) ≤ effectiveBalanceSum state := by
    rw [sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
    refine sum_map_le_sum_map fun j _ => ?_
    split <;> omega
  have totalOk : getTotalActiveBalance state = .ok (max preset.EFFECTIVE_BALANCE_INCREMENT
      (sumMarked state.validators.data (markIndices state.validators.data.size
        (getActiveValidatorIndices state (getCurrentEpoch state)))).toUInt64) := by
    rw [getTotalActiveBalance, getActiveValidatorIndicesChecked_of_size_le small held]
    exact getTotalBalance_ok_iff.mpr ⟨inside, Nat.lt_of_le_of_lt marked summed, rfl⟩
  refine ⟨roundToIncrement preset ((max preset.EFFECTIVE_BALANCE_INCREMENT
    (sumMarked state.validators.data (markIndices state.validators.data.size
      (getActiveValidatorIndices state (getCurrentEpoch state)))).toUInt64) /
        config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT), ?_⟩
  simp only [getConsolidationChurnLimit, show Fork.glamsterdam ≤ Fork.pq by decide,
    ↓reduceIte, totalOk, liftArith, Uint64.divChecked, quotient, Except.mapError, bind,
    Except.bind, pure, Except.pure]

/-- The upgraded registry has the effective balances of the merged registry, so the same sum. -/
theorem effectiveBalanceSum_eq_of_computeValidators {delay : Epoch}
    {sweepThresholds : Std.TreeMap Nat Gwei} {pre : BeaconState preset .hegota}
    {out : Array Validator} (ok : computeValidators delay pre sweepThresholds = .ok out)
    {post : BeaconState preset .pq} (validators : post.validators.data = out) :
    effectiveBalanceSum post = effectiveBalanceSum pre := by
  have size := (computeValidators_spec ok).1
  rw [effectiveBalanceSum_eq_sum_range, effectiveBalanceSum_eq_sum_range, validators, size]
  refine congrArg List.sum (List.map_congr_left fun i member => ?_)
  have hi : i < pre.validators.data.size := List.mem_range.mp member
  have ho : i < out.size := size ▸ hi
  rw [Array.getElem?_eq_getElem ho, Array.getElem?_eq_getElem hi]
  simp [(computeValidators_kept ok i hi ho).2.1]

/-- The upgrade from Heze to PQ succeeds under its conditions.

The forced exits add the unregistered delay to the current epoch.

The PQ payload committee is at most the one before.

Each nonzero pending payment names a builder, and the payment quorum of the Heze state is computed.

So the builder payments and withdrawals of the upgrade are computed.

The attesting sets of the upgrade epoch and the next are computed on the upgraded state:

- their seeds exist;
- the registry fits the shuffle (the proposer draw at the upgrade epoch needs that too);
- a full core and orbit fit their lists;
- the ring of sets has three epochs.

`upgradeAttestingSets_exists_ok` gives them.

The consolidation queue reopens at the first activation epoch, which fits 64 bits (`earliestRoom`).

The consolidation churn is then set on the state with the sets, before the lookahead:

- it reads the current attesting set, which the ring of three epochs holds (`three`);
- it divides by a positive quotient (`quotient`);
- it sums the merged effective balances, which fit 64 bits (`summed`).

The proposers of the upgrade epoch and of the lookahead are drawable on the upgraded registry.

The payload timeliness committees of those epochs are drawable on the state after the proposers.

The upgrade draws them from that state (spec 196f71028). -/
theorem upgradeToPqMerged_exists_ok {pre : BeaconState preset .hegota}
    (cap : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (delayRoom : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (named : ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size)
    (quorum : ∃ q, getBuilderPaymentQuorumThreshold pre = .ok q)
    (nextRoom : (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat <
      2 ^ 64)
    (fits : AttestingSetFits preset config) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The consolidation queue reopens at the first activation epoch.
    (earliestRoom : (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The consolidation churn of the upgraded state reads the merged effective balances.
    (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (summed : effectiveBalanceSum pre < 2 ^ 64)
    (drawable : ∀ delay out, computeValidators delay pre sweepThresholds = .ok out →
      ∀ post : BeaconState preset .pq, post.validators.data = out →
        post.randaoMixes.elements = pre.randaoMixes.elements →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64))
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (ptcDrawable : ∀ post, upgradeToPqMergedLookahead config sweepThresholds pre = .ok post →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable post (getCurrentEpoch pre + offset.toUInt64)) :
    ∃ post, upgradeToPqMerged config sweepThresholds pre = .ok post := by
  obtain ⟨out, outOk⟩ := computeValidators_exists_ok_of_lt (delay :=
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)
    (sweepThresholds := sweepThresholds) delayRoom
  obtain ⟨payments, paymentsOk⟩ := computeBuilderPendingPayments_exists_ok named
  obtain ⟨withdrawals, withdrawalsOk⟩ := computeBuilderPendingWithdrawals_exists_ok named quorum
  -- The merged upgrade runs the worker of `computeValidators` on the one dictionary it builds.
  have workerOk : computeValidatorsWith (upgradePqDataMap pre) sweepThresholds
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre = .ok out := outOk
  -- The sets, the consolidation churn, then the lookahead are computed on the upgraded state.
  --
  -- That state keeps the slot and the mixes, and writing the sets and the churn keeps them.
  have drawn : ∀ post : BeaconState preset .pq, post.slot = pre.slot →
      post.validators.data = out → post.randaoMixes.elements = pre.randaoMixes.elements →
      (∀ late : Fork.pq ≤ Fork.pq, post.attestingSets late = Vector.replicate _ default) →
      ∃ next, (do
        let post ← liftAccessor (upgradeAttestingSets config post)
        let churn ← liftAccessor (getConsolidationChurnLimit config post)
        let post := { post with consolidationBalanceToConsume := fun _ => churn }
        let l ← liftAccessor (initializeProposerLookahead post)
        return { post with proposerLookahead := fun _ => l } :
        Except TransitionError (BeaconState preset .pq)) = .ok next ∧ next.slot = pre.slot := by
    intro post slot validators mixes empty
    have epochPost : getCurrentEpoch post = getCurrentEpoch pre := by
      simp only [getCurrentEpoch, slot]
    have few := (drawable _ out outOk post validators mixes 0 (Nat.zero_le _)).few
    obtain ⟨written, writtenOk⟩ := upgradeAttestingSets_exists_ok (config := config) (post := post)
      (by rw [epochPost]; exact nextRoom) lookahead few fits (by
        rw [validators]
        intro v member
        obtain ⟨i, ho, rfl⟩ := Array.mem_iff_getElem.mp member
        obtain ⟨size, each⟩ := computeValidators_spec outOk
        have hi : i < pre.validators.data.size := size ▸ ho
        obtain ⟨w, computed, eq⟩ := each i hi ho
        -- PQ registration changes exit dates and keys but keeps the merged effective balance.
        rw [eq, upgradeSweepThreshold_effectiveBalance,
          upgradePqKeys_effectiveBalance, upgradePqValidator_eq computed]
        split <;> exact cap pre.validators.data[i] (Array.getElem_mem hi)) (by rw [three]; decide)
    have frame := upgradeAttestingSets_frame writtenOk
    have writtenValidators : written.validators.data = out := by
      rw [frame]
      exact validators
    -- The ring of three epochs holds the set of the upgrade epoch, with members in the registry.
    obtain ⟨-, writtenSlot, hold⟩ := RingHolds.of_upgradeAttestingSets three writtenOk empty
    have held : AttestingSetHeld written (getCurrentEpoch written) :=
      (RingHolds.window_eq (by simp only [getCurrentEpoch, writtenSlot]) hold).held_current
    have inRange := (upgradeAttestingSets_attestingSetsWellFormed writtenOk empty).inRange
    -- The consolidation churn sums the merged effective balances.
    obtain ⟨churn, churnOk⟩ := consolidationChurn_exists_ok_of_held (config := config) quotient
      (by rw [writtenValidators, ← validators]; omega)
      (by rw [effectiveBalanceSum_eq_of_computeValidators outOk writtenValidators]; exact summed)
      inRange held
    let churned := { written with consolidationBalanceToConsume := fun _ => churn }
    have epoch : getCurrentEpoch churned = getCurrentEpoch pre := by
      show getCurrentEpoch written = getCurrentEpoch pre
      rw [frame]; simp only [getCurrentEpoch, slot]
    obtain ⟨l, ok⟩ := initializeProposerLookahead_ok (state := churned)
      (by rw [epoch]; exact seedRoom) lookahead (by rw [epoch]; exact slotRoom)
      (by
        rw [epoch]
        refine drawable _ out outOk churned writtenValidators ?_
        show written.randaoMixes.elements = pre.randaoMixes.elements
        rw [frame]
        exact mixes)
    refine ⟨{ churned with proposerLookahead := fun _ => l }, ?_, ?_⟩
    · simp only [liftAccessor, Except.mapError, writtenOk, churnOk, ok, bind, Except.bind, pure,
        Except.pure, churned]
    · show written.slot = pre.slot
      rw [frame]
      exact slot
  -- The consolidation queue reopens at the first activation epoch.
  obtain ⟨earliest, earliestOk⟩ : ∃ e, (liftAccessor (liftArith
      (computeActivationExitEpoch preset (getCurrentEpoch pre))) :
        Except TransitionError Epoch) = .ok e := by
    -- `e + 1` fits, and so does `e + 1 + MAX_SEED_LOOKAHEAD`.
    have one : (getCurrentEpoch pre).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
      rw [UInt64.toNat_one]; omega
    have two : (getCurrentEpoch pre + 1).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
      rw [Uint64.toNat_add_of_lt one, UInt64.toNat_one]; omega
    refine ⟨getCurrentEpoch pre + 1 + preset.MAX_SEED_LOOKAHEAD, ?_⟩
    simp only [computeActivationExitEpoch, Uint64.addChecked_of_lt one,
      Uint64.addChecked_of_lt two, liftAccessor, liftArith, Except.mapError, bind, Except.bind]
  -- The upgrade up to the proposer lookahead succeeds and keeps the slot.
  have upToLookahead : ∃ mid, upgradeToPqMergedLookahead config sweepThresholds pre = .ok mid ∧
      mid.slot = pre.slot := by
    unfold upgradeToPqMergedLookahead
    simp only [workerOk, paymentsOk, withdrawalsOk, bind, Except.bind, ptc, ↓reduceDIte, pure,
      Except.pure, earliestOk]
    exact drawn _ rfl rfl rfl (fun _ => rfl)
  obtain ⟨mid, midOk, midSlot⟩ := upToLookahead
  have epochMid : getCurrentEpoch mid = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, midSlot]
  -- The committees of the upgrade epoch and the next are then drawn on that state.
  obtain ⟨window, windowOk⟩ := initializePtcWindow_ok (state := mid)
    (by rw [epochMid]; exact seedRoom) lookahead (by rw [epochMid]; exact slotRoom) slots
    (by rw [epochMid]; exact ptcDrawable mid midOk)
  simp only [upgradeToPqMerged, midOk, redrawUpgradePtcWindow, windowOk, liftAccessor,
    Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq, exists_eq']

/-- OPEN premise of the upgrade to PQ: the finalized epoch is at most the current epoch.

The upgrade computes the first slot of the finalized epoch, and fails when it overflows 64 bits.

This premise rules that out (`PqFinalizedNotAhead.finalizedSlot_lt`). -/
def PqFinalizedNotAhead (pre : BeaconState preset .hegota) : Prop :=
  pre.finalizedCheckpoint.epoch ≤ getCurrentEpoch pre

/-- The first slot of a finalized epoch that is not ahead of the current epoch fits 64 bits. -/
theorem PqFinalizedNotAhead.finalizedSlot_lt {pre : BeaconState preset .hegota}
    (notAhead : PqFinalizedNotAhead pre) :
    pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  have le := UInt64.le_iff_toNat_le.mp notAhead
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at le
  -- `e * k <= (s / k) * k <= s < 2^64`, for the slot `s` and `k` slots per epoch.
  calc pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat
      ≤ pre.slot.toNat / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat :=
        Nat.mul_le_mul_right _ le
    _ ≤ pre.slot.toNat := Nat.div_mul_le_self _ _
    _ < 2 ^ 64 := UInt64.toNat_lt _

/-- The upgrade to PQ succeeds where the specification does.

The merge succeeds (`mergeConsolidationRegistrations_exists_ok`).

The merged upgrade succeeds as `upgradeToPqMerged_exists_ok` says.

Its registry premises are read on the merged state.

The merge keeps the slot, so the epoch premises read on `pre`.

The merge applies the queued consolidations as well as the registered ones (`queued`).

The upgrade keeps the exit queue, clears the consolidation queue and resets its churn.

That is `upgrade_to_izar` at d0829cea3 (izar/fork.md :432–536). -/
theorem upgradeToPq_exists_ok {pre : BeaconState preset .hegota}
    (cap : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    -- The threshold pass reads the caps in order and adds an increment to a cap (spec 50179bbb9).
    (ordered : MergeCapsOrdered preset)
    (room : 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    (matched : BalancesMatch pre)
    (inRegistry : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size)
    (supply : 2 * balanceSum pre < 2 ^ 64)
    (delayRoom : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (nextRoom : (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat <
      2 ^ 64)
    (fits : AttestingSetFits preset config) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The merge applies the queued consolidations, so each names two validators of the registry.
    (queued : ∀ q ∈ (pre.pendingConsolidations (by decide)).data,
      q.sourceIndex.toNat < pre.validators.data.size ∧
        q.targetIndex.toNat < pre.validators.data.size)
    -- The consolidation queue reopens at the first activation epoch.
    (earliestRoom : (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (merged : ∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m →
      -- The consolidation churn of the upgrade sums the merged effective balances.
      effectiveBalanceSum m < 2 ^ 64 ∧
      (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
        payment.withdrawal.amount ≠ 0 →
          payment.withdrawal.builderIndex.toNat < (m.builders (by decide)).data.size) ∧
      (∃ q, getBuilderPaymentQuorumThreshold m = .ok q) ∧
      (∀ delay out, computeValidators delay m
          (registrationThresholds (removeUnfinalizedRegistrations pre)) = .ok out →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
            ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
      -- The payload timeliness committees are drawn after the proposers (spec 196f71028).
      ∀ post, upgradeToPqMergedLookahead config
          (registrationThresholds (removeUnfinalizedRegistrations pre)) m = .ok post →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          PtcDrawable post (getCurrentEpoch pre + offset.toUInt64))
    -- The finalized epoch is not ahead, so the finalized slot that the upgrade reads fits.
    (finalized : PqFinalizedNotAhead pre) :
    ∃ post, upgradeToPq config pre = .ok post := by
  -- The filter keeps a sublist of the registrations, so each still names a validator.
  obtain ⟨m, mergeOk⟩ := mergeConsolidationRegistrations_exists_ok
    (pre := removeUnfinalizedRegistrations pre) slots increment stored room matched
    (fun r member => inRegistry r (Array.mem_filter.mp member).1) queued supply
  have epoch := mergeConsolidationRegistrations_epoch mergeOk
  obtain ⟨summed, named, quorum, drawable, ptcDrawable⟩ := merged m mergeOk
  obtain ⟨mid, upgraded⟩ := upgradeToPqMerged_exists_ok (pre := m)
    ((mergeConsolidationRegistrations_keeps ordered mergeOk).2.2 cap)
    (by rw [epoch]; exact delayRoom)
    ptc (by rw [epoch]; exact seedRoom) lookahead (by rw [epoch]; exact slotRoom) named quorum
    (by rw [epoch]; exact nextRoom) fits three (by rw [epoch]; exact earliestRoom) quotient summed
    (by rw [epoch]; exact drawable) slots (by rw [epoch]; exact ptcDrawable)
  -- The upgrade passes the thresholds of the same registration pass.
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp mergeOk
  have thresholds : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
    unfold registrationThresholds
    rw [pass]
  rw [thresholds] at upgraded
  refine ⟨mid, ?_⟩
  unfold upgradeToPq
  simp only [liftArith, Uint64.divChecked, slots, ite_false, computeStartSlotAtEpoch,
    Uint64.mulChecked_of_lt finalized.finalizedSlot_lt, pass, liftAccessor, Except.mapError,
    bind, Except.bind, upgraded]

/-- Take a seed lookahead of one epoch or more.

Then the seed room of the upgrade's lookahead gives the seed room of the epoch after the upgrade. -/
theorem nextSeedRoom_of_lookahead {epoch : Epoch} (oneAhead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (seedRoom : epoch.toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64) :
    epoch.toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
  omega

/-- The mainnet and minimal presets look one epoch ahead for seeds. -/
theorem minSeedLookahead_pos_mainnet : 1 ≤ Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat := by decide

theorem minSeedLookahead_pos_minimal : 1 ≤ Preset.minimal.MIN_SEED_LOOKAHEAD.toNat := by decide

/-- `upgradeToPq_exists_ok` without the seed room of the epoch after the upgrade.

It holds for a seed lookahead of one epoch or more, as on mainnet and minimal. -/
theorem upgradeToPq_exists_ok_of_lookahead {pre : BeaconState preset .hegota}
    (cap : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (oneAhead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    -- The threshold pass reads the caps in order and adds an increment to a cap (spec 50179bbb9).
    (ordered : MergeCapsOrdered preset)
    (room : 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    (matched : BalancesMatch pre)
    (inRegistry : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size)
    (supply : 2 * balanceSum pre < 2 ^ 64)
    (delayRoom : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (fits : AttestingSetFits preset config) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The merge applies the queued consolidations, so each names two validators of the registry.
    (queued : ∀ q ∈ (pre.pendingConsolidations (by decide)).data,
      q.sourceIndex.toNat < pre.validators.data.size ∧
        q.targetIndex.toNat < pre.validators.data.size)
    -- The consolidation queue reopens at the first activation epoch.
    (earliestRoom : (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (merged : ∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m →
      -- The consolidation churn of the upgrade sums the merged effective balances.
      effectiveBalanceSum m < 2 ^ 64 ∧
      (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
        payment.withdrawal.amount ≠ 0 →
          payment.withdrawal.builderIndex.toNat < (m.builders (by decide)).data.size) ∧
      (∃ q, getBuilderPaymentQuorumThreshold m = .ok q) ∧
      (∀ delay out, computeValidators delay m
          (registrationThresholds (removeUnfinalizedRegistrations pre)) = .ok out →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
            ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
      -- The payload timeliness committees are drawn after the proposers (spec 196f71028).
      ∀ post, upgradeToPqMergedLookahead config
          (registrationThresholds (removeUnfinalizedRegistrations pre)) m = .ok post →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          PtcDrawable post (getCurrentEpoch pre + offset.toUInt64))
    -- The finalized epoch is not ahead, so the finalized slot that the upgrade reads fits.
    (finalized : PqFinalizedNotAhead pre) :
    ∃ post, upgradeToPq config pre = .ok post :=
  upgradeToPq_exists_ok cap slots increment stored ordered room matched inRegistry supply delayRoom
    ptc seedRoom lookahead slotRoom (nextSeedRoom_of_lookahead oneAhead seedRoom) fits three queued
    earliestRoom quotient merged finalized

/-- The conditions of `upgradeToPq_exists_ok` on a Heze state that `UpgradeReady` does not give.

`UpgradeReady` gives:

- the registrations inside the registry;
- the payload committee bound;
- the three epoch bounds.

`upgradeNext_exists_ok` takes the room for the unregistered delay on its own. -/
def PqUpgradeTotal (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  (∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) ∧
  preset.SLOTS_PER_EPOCH ≠ 0 ∧ preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
    preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16 ∧
    BalancesMatch pre ∧
    (MergeCapsOrdered preset ∧ 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64) ∧
    2 * balanceSum pre < 2 ^ 64 ∧
    (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
    AttestingSetFits preset config ∧ preset.ATTESTING_SET_EPOCHS = 3 ∧
    (∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m →
      -- The consolidation churn of the upgrade sums the merged effective balances.
      effectiveBalanceSum m < 2 ^ 64 ∧
      (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
        payment.withdrawal.amount ≠ 0 →
          payment.withdrawal.builderIndex.toNat < (m.builders (by decide)).data.size) ∧
      (∃ q, getBuilderPaymentQuorumThreshold m = .ok q) ∧
      (∀ delay out, computeValidators delay m
          (registrationThresholds (removeUnfinalizedRegistrations pre)) = .ok out →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
            ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
      -- The payload timeliness committees are drawn after the proposers (spec 196f71028).
      ∀ post, upgradeToPqMergedLookahead config
          (registrationThresholds (removeUnfinalizedRegistrations pre)) m = .ok post →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          PtcDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
    PqFinalizedNotAhead pre ∧
    -- The merge applies the queued consolidations, then the upgrade clears the queue.
    (∀ q ∈ (pre.pendingConsolidations (by decide)).data,
      q.sourceIndex.toNat < pre.validators.data.size ∧
        q.targetIndex.toNat < pre.validators.data.size) ∧
    -- The consolidation queue reopens at the first activation epoch, with a reset churn.
    (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64 ∧
    config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0

/-- A registered index of a Heze state is the index of one of its registrations. -/
theorem mem_pqRegisteredIndices {pre : BeaconState preset .hegota} {index : Nat}
    (registered : (pqRegisteredIndices pre).contains index = true) :
    ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex.toNat = index := by
  have held := Std.TreeSet.contains_iff_mem.mp registered
  unfold pqRegisteredIndices at held
  rw [← Array.foldl_toList] at held
  rcases mem_foldl_insert (fun r : ValidatorPQRegistration => r.validatorIndex.toNat) _ ∅ index
    held with empty | ⟨r, listed, rfl⟩
  · simp at empty
  · rw [upgradeValidatorRegistrations_eq_filter] at listed
    exact ⟨r, (Array.mem_filter.mp (Array.mem_toList_iff.mp listed)).1, rfl⟩

/-- The registered branch of PQ `compute_validators`, at spec 0272625d3.

That spec is a WIP mirror of pq-fast/gloas-min-ring 0272625d3.

This branch leaves a registered validator unchanged.

The upgrade then places its keys (`upgradePqKeys`).

Its activation follows Heze's rule, as before the upgrade.

The lookahead of the upgrade draws from these validators.

`computeValidators` applies it through `upgradePqValidator`.

`computeValidators_registered` shows that the two agree.
-/
def computeRegisteredValidator (_pre : BeaconState preset .hegota) (v : Validator) : Validator := v

/-- The upgrade to PQ leaves a registered validator as `computeRegisteredValidator` gives it.

It holds the keys that `upgradePqKeys` places. -/
theorem computeValidators_registered {delay : Epoch} {pre : BeaconState preset .hegota}
    {sweepThresholds : Std.TreeMap Nat Gwei} {out : Array Validator}
    (ok : computeValidators delay pre sweepThresholds = .ok out) {i : Nat} {v : Validator}
    (found : pre.validators.data[i]? = some v)
    (registered : (pqRegisteredIndices pre).contains i = true) :
    out[i]? = some (upgradeSweepThreshold preset sweepThresholds i
      (upgradePqKeys (upgradePqData pre i) (computeRegisteredValidator pre v))) := by
  obtain ⟨size, each⟩ := computeValidators_spec ok
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have ho : i < out.size := size ▸ hi
  obtain ⟨w, computed, eq⟩ := each i hi ho
  have same := upgradePqValidator_eq computed
  simp only [registered, ↓reduceIte] at same
  rw [Array.getElem?_eq_getElem ho, eq, same]
  rfl

/-- At least `SLOTS_PER_EPOCH` registered, unslashed validators are active at an epoch.

They are active as the upgrade leaves them.

The indices are distinct positions of the registry. -/
def PqUpgradeLiveAt (pre : BeaconState preset .hegota) (epoch : Epoch) : Prop :=
  ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
    ∀ i ∈ indices, ∃ v : Validator, pre.validators.data[i]? = some v ∧
      (pqRegisteredIndices pre).contains i = true ∧ v.slashed = false ∧
      isActiveValidator (computeRegisteredValidator pre v) epoch = true

/-- PQ liveness at the upgrade (spec 196f71028, fork.md).

`PqUpgradeLiveAt` holds in each epoch that the upgrade draws for.

They are its own epoch and the `MIN_SEED_LOOKAHEAD` epochs after it.

The upgrade draws a payload timeliness committee for each of their slots, from its committees.

So each slot needs a validator. -/
def PqUpgradeReady (pre : BeaconState preset .hegota) : Prop :=
  ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    PqUpgradeLiveAt pre (getCurrentEpoch pre + offset.toUInt64)

/-- A successful upgrade of a merged Heze state has `SLOTS_PER_EPOCH` attesting validators.

It has them in each epoch that it draws for (spec 196f71028).

It draws the payload timeliness committee of the first slot of each such epoch.

With fewer attesting validators than slots, that slot has no member of its beacon committees. -/
theorem slots_le_active_of_upgradeToPqMerged {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {offset : Nat}
    (within : offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat) :
    preset.SLOTS_PER_EPOCH.toNat ≤
      (getActiveValidatorIndices post (getCurrentEpoch pre + offset.toUInt64)).length := by
  -- Position `(offset + 1) * P` holds the committee of the first slot of that epoch.
  have inside : (offset + 1) * preset.SLOTS_PER_EPOCH.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_lt_mul_of_pos_right (by omega) positive
  obtain ⟨slot, slotOk, computed⟩ :=
    (upgradeToPqMerged_ptcWindow ok inside).2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have rest : (offset + 1) * preset.SLOTS_PER_EPOCH.toNat - preset.SLOTS_PER_EPOCH.toNat =
      offset * preset.SLOTS_PER_EPOCH.toNat := by
    rw [Nat.succ_mul]
    omega
  rw [rest] at slotOk
  have epoch := computeEpochAtSlot_ptcWindowSlot_eq_add positive slotOk
  rw [Nat.mul_div_cancel _ positive] at epoch
  have first := ptcWindowSlot_toNat_mod positive slotOk
  rw [Nat.mul_mod_left] at first
  refine Nat.le_of_not_lt fun few => computePtc_ne_ok_of_lt_slots first ?_ _ computed
  rw [epoch]
  exact few

/-- The conditions under which the upgrade from the fork of a state to the next fork succeeds.

They are those of the totality theorem of that upgrade.

A fork with no next fork, such as PQ, is never ready. -/
def UpgradeReady (forked : ForkedBeaconState preset) : Prop :=
  match forked with
  | ⟨.phase0, pre⟩ =>
    (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      preset.SYNC_COMMITTEE_SIZE ≠ 0 ∧ SyncDrawable pre ∧
      ∀ attestation ∈ (pre.previousEpochAttestations (by decide)).data.toList,
        (∃ flags, getAttestationParticipationFlagIndices pre attestation.data
            attestation.inclusionDelay pre.latestBlockHeader.slot = .ok flags) ∧
          ∃ attesters, getPendingAttestingIndices pre attestation = .ok attesters
  | ⟨.altair, _⟩ => True
  | ⟨.bellatrix, _⟩ => True
  | ⟨.shapella, _⟩ => True
  | ⟨.dencun, pre⟩ =>
    BalancesMatch pre ∧ effectiveBalanceSum pre < 2 ^ 64 ∧
      (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64 ∧
      2 * pre.validators.data.size ≤ preset.PENDING_DEPOSITS_LIMIT.toNat
  | ⟨.pectra, pre⟩ =>
    (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        ProposersDrawable pre (getCurrentEpoch pre + offset.toUInt64)
  | ⟨.fusaka, pre⟩ =>
    (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
      preset.SLOTS_PER_EPOCH ≠ 0 ∧
      (∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable pre (getCurrentEpoch pre + offset.toUInt64)) ∧
      pendingAmount (pre.pendingDeposits (by decide)).data.toList < 2 ^ 64
  | ⟨.glamsterdam, _⟩ => True
  -- The upgrade to PQ draws the proposers of its epoch and the lookahead on the upgraded state.
  | ⟨.hegota, pre⟩ =>
    (∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size) ∧
      preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat ∧
      (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
      ∀ delay out, computeValidators delay pre
          (registrationThresholds (removeUnfinalizedRegistrations pre)) = .ok out →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = pre.randaoMixes.elements →
          ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
            ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)
  | _ => False

/-- The upgrade to the next fork succeeds under the conditions of that upgrade. -/
theorem upgradeNext_exists_ok {forked : ForkedBeaconState preset}
    -- The upgrade to Electra divides by the churn quotient.
    (quotient : forked.fork = .dencun → config.CHURN_LIMIT_QUOTIENT ≠ 0)
    -- The upgrade to PQ adds the unregistered delay to the current epoch.
    (delayRoom : forked.fork = .hegota → (getCurrentEpoch forked.state).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    -- The upgrade to PQ merges consolidation entries, and computes the builder payments.
    --
    -- It also computes the attesting sets, keeps the exit queue and clears the consolidation queue.
    (pqTotal : ∀ pre : BeaconState preset .hegota, forked = ⟨.hegota, pre⟩ →
      PqUpgradeTotal config pre)
    (ready : UpgradeReady forked) : ∃ next, upgradeNext config checks forked = .ok next := by
  obtain ⟨fork, pre⟩ := forked
  cases fork with
  | phase0 =>
    obtain ⟨room, look, members, drawable, translated⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToAltair_exists_ok (config := config) room look members
      drawable translated
    exact ⟨⟨⟨.altair, post⟩, (by decide : Fork.phase0 < .altair)⟩, by simp [upgradeNext, ok]⟩
  -- The upgrades to Bellatrix, Capella and Deneb only carry fields, so they never fail.
  | altair => exact ⟨_, rfl⟩
  | bellatrix => exact ⟨_, rfl⟩
  | shapella => exact ⟨_, rfl⟩
  | dencun =>
    obtain ⟨matched, summed, room, queue⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToElectra_exists_ok (config := config) (quotient rfl) matched summed
      room queue
    exact ⟨⟨⟨.pectra, post⟩, (by decide : Fork.dencun < .pectra)⟩, by simp [upgradeNext, ok]⟩
  | pectra =>
    obtain ⟨seedRoom, look, slotRoom, drawable⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToFulu_ok (config := config) seedRoom look slotRoom drawable
    exact ⟨⟨⟨.fusaka, post⟩, (by decide : Fork.pectra < .fusaka)⟩, by simp [upgradeNext, ok]⟩
  | fusaka =>
    obtain ⟨seedRoom, look, slotRoom, perEpoch, drawable, funded⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToGloas_ok (config := config) (checks := checks) seedRoom
      look slotRoom perEpoch drawable funded
    exact ⟨⟨⟨.glamsterdam, post⟩, (by decide : Fork.fusaka < .glamsterdam)⟩,
      by simp [upgradeNext, ok]⟩
  -- The upgrade to Heze always succeeds.
  | glamsterdam =>
    have ok : upgradeToHeze config pre = .ok (upgradeHezeFields config pre) :=
      upgradeToHeze_ok_iff.mpr rfl
    exact ⟨⟨⟨.hegota, upgradeHezeFields config pre⟩, (by decide : Fork.glamsterdam < .hegota)⟩,
      by simp [upgradeNext, ok]⟩
  | hegota =>
    obtain ⟨inRegistry, ptc, seedRoom, look, slotRoom, -⟩ := ready
    obtain ⟨cap, slots, increment, stored, matched, ⟨ordered, room⟩, supply, nextRoom, fits, three,
      merged, finalized, queued, earliestRoom, quotient⟩ := pqTotal pre rfl
    obtain ⟨post, ok⟩ := upgradeToPq_exists_ok (config := config) cap slots increment stored
      ordered room matched inRegistry supply (delayRoom rfl) ptc seedRoom look slotRoom nextRoom
      fits three queued earliestRoom quotient merged finalized
    exact ⟨⟨⟨.pq, post⟩, (by decide : Fork.hegota < .pq)⟩, by simp [upgradeNext, ok]⟩
  | _ => exact ready.elim

/-- The upgrades due at a slot succeed, and keep a property, when each due upgrade does.

The property must hold at the start.

From each state with the property at which an upgrade is due, that upgrade must succeed.

The state it returns must have the property too. -/
theorem processUpgrades_exists_ok {property : ForkedBeaconState preset → Prop}
    {forked : ForkedBeaconState preset} (holds : property forked)
    (step : ∀ reached, property reached → upgradeDue config reached = true →
      ∃ next, upgradeNext config checks reached = .ok next ∧ property next.val) :
    ∃ after, processUpgrades config checks forked = .ok after ∧ property after := by
  fun_induction processUpgrades config checks forked with
  | case1 forked due more =>
    obtain ⟨next, nextOk, nextHolds⟩ := step forked holds due
    obtain ⟨after, afterOk, afterHolds⟩ := more next nextHolds
    refine ⟨after, ?_, afterHolds⟩
    rw [nextOk]
    exact afterOk
  | case2 forked notDue =>
    exact ⟨forked, rfl, holds⟩

/-- Before Altair, one slot keeps or rotates the two lists of pending attestations.

Inside an epoch it keeps both lists.

At an epoch boundary the current list becomes the previous one, and the current list is emptied. -/
theorem advanceSlot_pending {fork : Fork} {state after : BeaconState preset fork}
    (before : fork < .altair) (computed : advanceSlot config checks state = .ok after) :
    ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat ∧
      after.previousEpochAttestations before = state.previousEpochAttestations before ∧
      after.currentEpochAttestations before = state.currentEpochAttestations before) ∨
    ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 ∧
      after.previousEpochAttestations before = state.currentEpochAttestations before ∧
      (after.currentEpochAttestations before).data = #[]) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have stateEpoch := getCurrentEpoch_toNat state
  have afterEpoch := getCurrentEpoch_toNat run.result
  dsimp only at afterEpoch
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, kept⟩ := epochIfLast_cases run.epochedOk
  · obtain ⟨rotated, emptied⟩ := processEpoch_pendingRotation before epochedOk
    refine Or.inr ⟨?_, ?_, emptied⟩
    · rw [afterEpoch, stateEpoch]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    · show run.epoched.previousEpochAttestations before = _
      rw [rotated, cachedEq]
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · rw [afterEpoch, stateEpoch]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    · show run.epoched.previousEpochAttestations before = _
      rw [kept, cachedEq]
    · show run.epoched.currentEpochAttestations before = _
      rw [kept, cachedEq]

/-- Before Altair, a run of slots acts on the two lists of pending attestations by its epoch gap.

Within one epoch it keeps both lists.

One epoch later it has rotated them once.

Two or more epochs later both lists are empty. -/
private theorem advanceSlots_pending {fork : Fork} (before : fork < .altair) :
    ∀ (count : Nat) {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
      ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat →
        after.previousEpochAttestations before = state.previousEpochAttestations before ∧
        after.currentEpochAttestations before = state.currentEpochAttestations before) ∧
      ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 →
        after.previousEpochAttestations before = state.currentEpochAttestations before ∧
        (after.currentEpochAttestations before).data = #[]) ∧
      ((getCurrentEpoch state).toNat + 2 ≤ (getCurrentEpoch after).toNat →
        (after.previousEpochAttestations before).data = #[] ∧
        (after.currentEpochAttestations before).data = #[])
  | 0, state, after, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
  | count + 1, state, after, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨mid, midOk, rest⟩ := computed
    obtain ⟨zero, one, two⟩ := advanceSlots_pending before count rest
    have mono : (getCurrentEpoch mid).toNat ≤ (getCurrentEpoch after).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlots_slot count rest]
      exact Nat.div_le_div_right (by omega)
    rcases advanceSlot_pending before midOk with ⟨same, prev, cur⟩ | ⟨step, prev, cur⟩
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := zero (by omega)
        exact ⟨a.trans prev, b.trans cur⟩
      · obtain ⟨a, b⟩ := one (by omega)
        exact ⟨a.trans cur, b⟩
      · exact two (by omega)
    · refine ⟨fun h => by omega, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := zero (by omega)
        exact ⟨a.trans prev, by rw [b]; exact cur⟩
      · by_cases h1 : (getCurrentEpoch after).toNat = (getCurrentEpoch mid).toNat + 1
        · obtain ⟨a, b⟩ := one h1
          exact ⟨by rw [a, cur], b⟩
        · exact two (by omega)

/-- Before Altair, a run of slots clears the pending attestations two epochs later.

The epoch at the end must be at least two more than the epoch at the start.

Both the list of the previous epoch and the list of the current epoch are then empty.

The upgrade to Altair then has none to translate. -/
theorem advanceSlots_pendingAttestations_empty {fork : Fork} {state after : BeaconState preset fork}
    (before : fork < .altair) {count : Nat}
    (computed : advanceSlots config checks count state = .ok after)
    (later : (getCurrentEpoch state).toNat + 2 ≤ (getCurrentEpoch after).toNat) :
    (after.previousEpochAttestations before).data = #[] ∧
      (after.currentEpochAttestations before).data = #[] :=
  -- One epoch moves the list of the current epoch to the previous one, and starts an empty list.
  --
  -- So two epochs later both lists are empty.
  (advanceSlots_pending before count computed).2.2 later

end EthLib.Consensus
