module

public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Participation
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitRewards
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BlockRewards
public import EthLib.Consensus.BeaconApi.Duties
import EthLib.Consensus.Proofs.Transition.EpochParticipation
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.InactivityLeak
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.EligibilityAppended
import Batteries.Data.UInt

/-!
# The reads of one epoch, as natural numbers

The active total, the sync reward and the seats of a validator have values as natural numbers.

From Altair, the rewards pass moves the balance of one validator within an envelope.

The envelope reads only three things before the pass, besides the active total.

They are the effective balances, the balances and the inactivity scores.

From PQ the active total reads the attester records too.

Inside one epoch a run keeps its fork and the keys of its current sync committee.

A run that ends in the next epoch splits at the one slot that crosses.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The active effective balances of a state as a natural number, at least one increment.

It sums the validators of the active indices of the current epoch, each once.

From PQ those indices are the attesting set, so a validator outside it does not count.

It is the value of each successful active-balance read, and says nothing about success. -/
def activeBalanceTotal {fork : Fork} (state : BeaconState preset fork) : ℕ :=
  max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (sumMarked state.validators.data (markIndices state.validators.data.size
      (getActiveValidatorIndices state (getCurrentEpoch state))))

/-- A successful active-balance read is the sum of the effective balances of the active set.

A total below one increment is read as one increment. -/
theorem getTotalActiveBalance_toNat {fork : Fork} {state : BeaconState preset fork}
    {total : Gwei} (computed : getTotalActiveBalance state = .ok total) :
    total.toNat = activeBalanceTotal state := by
  obtain ⟨indices, checked, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨-, lt, rfl⟩ := getTotalBalance_ok_iff.mp computed
  rw [activeBalanceTotal, ← getActiveValidatorIndicesChecked_ok checked, UInt64.toNat_max,
    Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]

/-- The successful flag denominator, as a natural number, reads the previous set from PQ. -/
def flagBalanceTotal {fork : Fork} (state : BeaconState preset fork) : ℕ :=
  if .pq ≤ fork then
    max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (sumMarked state.validators.data (markIndices state.validators.data.size
        (getActiveValidatorIndices state (getPreviousEpoch state))))
  else activeBalanceTotal state

private theorem flagRewardBalance_toNat {fork : Fork} {state : BeaconState preset fork}
    {total : Gwei} (computed : flagRewardBalance state = .ok total) :
    total.toNat = flagBalanceTotal state := by
  by_cases pq : .pq ≤ fork
  · simp only [flagRewardBalance, flagBalanceTotal, pq, ↓reduceIte] at computed ⊢
    obtain ⟨indices, checked, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨-, lt, rfl⟩ := getTotalBalance_ok_iff.mp computed
    rw [← getActiveValidatorIndicesChecked_ok checked, UInt64.toNat_max,
      Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]
  · simp only [flagRewardBalance, flagBalanceTotal, pq, ↓reduceIte] at computed ⊢
    exact getTotalActiveBalance_toNat computed

/-- Before PQ, a successful active-balance read sums the effective balances at some positions.

They are the positions active in the current epoch. -/
theorem getTotalActiveBalance_toNat_of_lt_pq {fork : Fork} {state : BeaconState preset fork}
    (before : fork < .pq) {total : Gwei} (computed : getTotalActiveBalance state = .ok total) :
    total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (∑ i ∈ (Finset.range state.validators.data.size).filter
          (fun i => isActiveAtFork state (getCurrentEpoch state) i = true),
        ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) := by
  obtain ⟨indices, checked, weighed⟩ := bind_ok_iff.mp computed
  obtain ⟨-, lt, rfl⟩ := getTotalBalance_ok_iff.mp weighed
  have sum : sumMarked state.validators.data (markIndices state.validators.data.size indices) =
      ∑ i ∈ (Finset.range state.validators.data.size).filter
          (fun i => isActiveAtFork state (getCurrentEpoch state) i = true),
        ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 := by
    rw [sumMarked_eq_sum, Finset.sum_filter, Finset.sum_eq_multiset_sum, Finset.range_val,
      ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]
    congr 1
    refine List.map_congr_left fun j member => ?_
    have inside := List.mem_range.mp member
    -- Before PQ an index counts in the active stake exactly when its validator is active.
    have plain (index : ValidatorIndex) (validator : Validator) :
        isAttestingAtFork state index validator (getCurrentEpoch state) =
          isActiveValidatorAtFork fork validator (getCurrentEpoch state) := by
      unfold isAttestingAtFork
      split
      · rename_i pq
        exact absurd pq (Nat.not_le_of_lt before)
      · rfl
    -- The mark of a position is set exactly when the position is active.
    have marked :
        (indices.any (·.toNat == j)) = isActiveAtFork state (getCurrentEpoch state) j := by
      have activeIff : isActiveAtFork state (getCurrentEpoch state) j = true ↔ ∃ validator,
          state.validators.data[j]? = some validator ∧
            isActiveValidatorAtFork fork validator (getCurrentEpoch state) = true := by
        cases found : state.validators.data[j]? <;> simp [isActiveAtFork, found]
      rw [Bool.eq_iff_iff, List.any_eq_true, activeIff]
      constructor
      · rintro ⟨x, member, equal⟩
        have := (mem_iff_of_getActiveValidatorIndicesChecked_ok
          (AttestingSetsInRange.of_lt before state) checked).mp member
        rw [beq_iff_eq] at equal
        rw [equal] at this
        simpa only [plain] using this
      · rintro ⟨validator, found, active⟩
        have fits := lt_of_getActiveValidatorIndicesChecked_ok before checked found active
        have same : j.toUInt64.toNat = j := by
          rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
        refine ⟨j.toUInt64, (mem_iff_of_getActiveValidatorIndicesChecked_ok
          (AttestingSetsInRange.of_lt before state) checked).mpr
          ⟨validator, by rw [same]; exact found, by rw [plain]; exact active⟩, ?_⟩
        rw [beq_iff_eq, same]
    rw [getElem?_markIndices]
    simp only [inside, ↓reduceIte, Option.getD_some, marked]
  rw [← sum, UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]

/-- The participant reward of the sync committee as a natural number, from the active total.

It is the value of each successful read of that reward, and says nothing about success. -/
def syncRewardAt {fork : Fork} (state : BeaconState preset fork) : ℕ :=
  if Fork.pq ≤ fork then 0 else
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
      (activeBalanceTotal state).sqrt *
      (activeBalanceTotal state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
    SYNC_REWARD_WEIGHT.toNat / WEIGHT_DENOMINATOR.toNat / preset.SLOTS_PER_EPOCH.toNat /
      preset.SYNC_COMMITTEE_SIZE.toNat

/-- A successful read of the participant reward of the sync committee is its natural value. -/
theorem syncParticipantReward_toNat {fork : Fork} {state : BeaconState preset fork}
    {reward : Gwei} (computed : syncParticipantReward state = .ok reward) :
    reward.toNat = syncRewardAt state := by
  by_cases pq : Fork.pq ≤ fork
  · have zero : reward = 0 := by
      simpa [syncParticipantReward, pq] using computed.symm
    simp [syncRewardAt, pq, zero]
  obtain ⟨total, perIncrement, totalOk, perOk, perValue, rewardValue⟩ :=
    syncParticipantReward_ok (Nat.lt_of_not_le pq) computed
  rw [rewardValue, perValue, getTotalActiveBalance_toNat totalOk]
  simp only [syncRewardAt, ite_eq_right pq]

/-- The seats of a validator in the current sync committee: the members that hold its key.

From PQ the state has no sync committee, so a validator has no seat. -/
def syncSeats {fork : Fork} (state : BeaconState preset fork) (altair : .altair ≤ fork)
    (i : ℕ) : ℕ :=
  if before : fork < .izar then
    ((state.currentSyncCommittee ⟨altair, before⟩).value.pubkeys.toList.filter fun key =>
      (state.validators.data[i]?).any (·.pubkey == key)).length
  else 0

/-- The entries of a numbered list that hold a value are as many as the matches in the list. -/
private theorem length_filter_zipIdx {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    ((l.zipIdx).filter (·.1 == x)).length = (l.filter (fun k => x == k)).length := by
  have numbered : (l.zipIdx.filter (·.1 == x)).map Prod.fst =
      (l.zipIdx.map Prod.fst).filter (· == x) := by
    rw [List.filter_map]
    rfl
  rw [← List.length_map (f := Prod.fst), numbered, List.zipIdx_map_fst]
  congr 1
  exact List.filter_congr fun k _ => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨Eq.symm, Eq.symm⟩

/-- The seats of a validator are as many as the seats that the duties of the beacon API list. -/
theorem syncSeats_eq_length {fork : Fork} (state : BeaconState preset fork)
    (during : .altair ≤ fork ∧ fork < .izar) {i : ℕ} {validator : Validator}
    (found : state.validators.data[i]? = some validator) :
    syncSeats state during.1 i =
      (BeaconApi.syncSeats (state.currentSyncCommittee during).value validator.pubkey).length := by
  unfold syncSeats BeaconApi.syncSeats
  rw [dite_eq_left during.2, found, List.length_map, length_filter_zipIdx]
  rfl

/-- Deltas applied in turn to one balance move it up by at most their rewards.

They move it down by at most their penalties.

Each addition of a reward is checked, so none wraps. -/
private theorem foldlM_deltas_bounds {j : Nat} :
    -- For any deltas and any balances `balance` and `result`:
    ∀ {deltas : List RewardsAndPenalties} {balance result : Gwei},
      -- Applying the deltas in turn at position `j` takes `balance` to `result`.
      deltas.foldlM (fun balance delta => (addChecked balance (delta.rewards.getD j 0)).map
          fun raised => saturatingSub raised (delta.penalties.getD j 0)) balance = .ok result →
        -- The balance rises by at most the sum of the rewards at `j`.
        result.toNat ≤ balance.toNat + (deltas.map fun delta =>
            (delta.rewards.getD j 0).toNat).sum ∧
          -- It falls by at most the sum of the penalties at `j`.
          balance.toNat ≤ result.toNat + (deltas.map fun delta =>
              (delta.penalties.getD j 0).toNat).sum
  | [], balance, result, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | delta :: rest, balance, result, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨next, stepped, folded⟩ := computed
    obtain ⟨up, down⟩ := foldlM_deltas_bounds folded
    cases added : addChecked balance (delta.rewards.getD j 0) with
    | error failure =>
      rw [added] at stepped
      cases stepped
    | ok raised =>
      rw [added] at stepped
      simp only [Except.map, Except.ok.injEq] at stepped
      subst stepped
      have sum := (addChecked_ok_iff.mp added).2
      simp only [List.map_cons, List.sum_cons, toNat_saturatingSub] at up down ⊢
      omega

/-- The balance of a set of validators active in the previous epoch, in whole increments. -/
theorem getTotalBalance_increments_le {fork : Fork} {state : BeaconState preset fork}
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    (prevActive : ∀ pq : .pq ≤ fork, ∀ set,
      getAttestingSet state pq (getPreviousEpoch state) = .ok set →
        ∀ index ∈ set.members, ∀ v, state.validators.data[index.toNat]? = some v →
          isActiveValidator v (getPreviousEpoch state) = true)
    {indices : List ValidatorIndex} {balance : Gwei}
    -- The total balance of `indices` is `balance`, read as one increment when below one.
    (weighed : getTotalBalance state indices = .ok balance)
    -- Each validator of `indices` is active in the previous epoch.
    (active : ∀ index ∈ indices, index ∈ getActiveValidatorIndices state (getPreviousEpoch state)) :
    -- In whole increments, `balance` is at most the larger of one and a bound.
    balance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      -- The bound is the effective balance of all validators active then, in whole increments.
      max 1 ((∑ i ∈ (Finset.range state.validators.data.size).filter
          (fun i => isActiveAt state (getPreviousEpoch state) i = true),
        ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  obtain ⟨_, small, rfl⟩ := getTotalBalance_ok_iff.mp weighed
  rw [UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  -- Each marked validator is active in the previous epoch.
  have marked : sumMarked state.validators.data
      (markIndices state.validators.data.size indices) ≤
      ∑ i ∈ (Finset.range state.validators.data.size).filter
          (fun i => isActiveAt state (getPreviousEpoch state) i = true),
        ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 := by
    rw [sumMarked_eq_sum, Finset.sum_filter, Finset.sum_eq_multiset_sum, Finset.range_val,
      ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]
    refine sum_map_le_sum_map fun j member => ?_
    have inside := List.mem_range.mp member
    rw [getElem?_markIndices]
    simp only [inside, ↓reduceIte, Option.getD_some]
    split
    · rename_i listed
      obtain ⟨index, member, named⟩ := List.any_eq_true.mp listed
      rw [beq_iff_eq] at named
      -- The position is in the registry, so it names a validator.
      --
      -- It is active in the previous epoch.
      --
      -- From PQ that follows from the previous set, and before PQ from its activity.
      obtain ⟨validator, found⟩ : ∃ v, state.validators.data[index.toNat]? = some v :=
        ⟨_, by rw [named]; exact Array.getElem?_eq_getElem inside⟩
      have plain : isActiveValidator validator (getPreviousEpoch state) = true := by
        by_cases pq : .pq ≤ fork
        · obtain ⟨set, read, inSet⟩ := (mem_getActiveValidatorIndices_pq pq).mp
            (active index member)
          exact prevActive pq set read index inSet validator found
        · have before := Nat.lt_of_not_le pq
          obtain ⟨v, found', isActive⟩ := (mem_getActiveValidatorIndices within
            (AttestingSetsInRange.of_lt before state)).mp (active index member)
          rw [found] at found'
          cases found'
          exact isActiveValidator_of_isAttestingAtFork
            (AttestingSetsWellFormed.of_lt before state).active found isActive
      rw [named] at found
      have activeAt : isActiveAt state (getPreviousEpoch state) j = true :=
        isActiveAt_eq_true_iff.mpr ⟨validator, found, plain⟩
      simp [activeAt]
    · exact Nat.zero_le _
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = inc at *
  rcases Nat.eq_zero_or_pos inc with zero | positive
  · simp [zero]
  -- One increment counts as one, and a larger balance counts its whole increments.
  have bound : max inc (sumMarked state.validators.data
      (markIndices state.validators.data.size indices)) / inc ≤
      max 1 (sumMarked state.validators.data
        (markIndices state.validators.data.size indices) / inc) := by
    rcases Nat.le_total inc (sumMarked state.validators.data
      (markIndices state.validators.data.size indices)) with le | le
    · rw [Nat.max_eq_right le]
      exact Nat.le_max_right _ _
    · rw [Nat.max_eq_left le, Nat.div_self positive]
      exact Nat.le_max_left _ _
  exact bound.trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    (Nat.div_le_div_right marked).trans (Nat.le_max_right _ _)⟩)

/-- The orbit scaling of a flag delta at `j` is at most the delta times `s`.

From PQ `s` is `max 1 scale`.

From PQ a previous orbit that names `j` must name it once, with `C ≤ s · K`.

So it scales the delta once by at most `s`.

Before PQ `s` is one. -/
private theorem orbitScaleAt_le_mul {fork : Fork} {state : BeaconState preset fork}
    {scale j : ℕ}
    (fit : ∀ pq : .pq ≤ fork, ∀ set,
      getAttestingSet state pq (getPreviousEpoch state) = .ok set →
        0 < set.orbit.data.toList.countP (·.toNat == j) →
          set.orbit.data.toList.countP (·.toNat == j) = 1 ∧
            set.orbitCandidateCount.toNat ≤ max 1 scale * set.orbit.data.size) (x : ℕ) :
    orbitScaleAt state j x ≤ x * if .pq ≤ fork then max 1 scale else 1 := by
  by_cases pq : .pq ≤ fork
  · simp only [pq, ↓reduceIte]
    have floor : x ≤ x * max 1 scale := Nat.le_mul_of_pos_right x (by omega)
    -- A slashed validator keeps its delta.
    by_cases slashed : (state.validators.data[j]?).any (·.slashed) = true
    · exact (Nat.le_of_eq (orbitScaleAt_of_slashed slashed x)).trans floor
    unfold orbitScaleAt
    rw [dite_eq_left_of_eq_true (eq_true pq), ite_eq_right slashed]
    cases read : getAttestingSet state pq (getPreviousEpoch state) with
    | error => exact floor
    | ok set =>
      dsimp only
      rcases Nat.eq_zero_or_pos (set.orbit.data.toList.countP (·.toNat == j)) with zero | hit
      · rw [zero]
        exact floor
      obtain ⟨one, scaled⟩ := fit pq set read hit
      rw [one]
      show x * set.orbitCandidateCount.toNat / set.orbit.data.size ≤ x * max 1 scale
      rcases Nat.eq_zero_or_pos set.orbit.data.size with empty | nonempty
      · rw [empty, Nat.div_zero]
        exact Nat.zero_le _
      · refine Nat.div_le_of_le_mul ?_
        calc x * set.orbitCandidateCount.toNat ≤ x * (max 1 scale * set.orbit.data.size) :=
              Nat.mul_le_mul_left _ scaled
          _ = set.orbit.data.size * (x * max 1 scale) := by ac_rfl
  · simp only [pq, ↓reduceIte, Nat.mul_one, orbitScaleAt_of_lt (Nat.lt_of_not_le pq), le_refl]

/-- From Altair, the end of an epoch moves the balance of one validator within an envelope. -/
private theorem processRewardsAndPenalties_balance_le_of_altair
    {fork : Fork} {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {after : BeaconState preset fork} (altair : .altair ≤ fork)
    -- The registry of `state` is within its limit, which the envelope needs.
    (within : state.RegistryWithinLimit)
    -- From PQ each member of the previous attesting set is active in the previous epoch.
    (prevActive : ∀ pq : .pq ≤ fork, ∀ set,
      getAttestingSet state pq (getPreviousEpoch state) = .ok set →
        ∀ index ∈ set.members, ∀ v, state.validators.data[index.toNat]? = some v →
          isActiveValidator v (getPreviousEpoch state) = true)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- The index `j` is a position of the registry.
    (j : Nat) (inside : j < state.validators.data.size)
    -- From PQ a previous orbit that names `j` names it once, with `C ≤ max 1 scale · K`.
    {scale : ℕ} (fit : ∀ pq : .pq ≤ fork, ∀ set,
      getAttestingSet state pq (getPreviousEpoch state) = .ok set →
        0 < set.orbit.data.toList.countP (·.toNat == j) →
          set.orbit.data.toList.countP (·.toNat == j) = 1 ∧
            set.orbitCandidateCount.toNat ≤ max 1 scale * set.orbit.data.size)
    -- The number `base` bounds each successful read of the base reward of `j`.
    {base : ℕ} (based : ∀ total reward, getBaseRewardTotal config state = .ok total →
      getBaseReward state total j.toUInt64 = .ok reward → reward.toNat ≤ base) :
    -- The envelope reads only the effective balances, the balances and the inactivity scores.
    --
    -- From PQ the active total reads the attester records too.
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    -- The effective balance at position `i` is that of its validator, or zero past the registry.
    let effective (i : Nat) := ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0
    -- The flag denominator is `total`, at least one increment, and a successful read returns it.
    let total := flagBalanceTotal state
    -- The numerator is the previous active effective balance, in increments and at least one.
    let num := max 1 ((∑ i ∈ (Finset.range state.validators.data.size).filter
      (fun i => isActiveAt state (getPreviousEpoch state) i = true), effective i) / inc)
    -- The denominator is measured in increments and is at least one.
    let den := max 1 (total / inc)
    -- The score is the inactivity score of `j`, or zero past the scores.
    let score := (((state.inactivityScores altair).data[j]?).map (·.toNat)).getD 0
    -- The orbit scales each flag delta by at most `max 1 scale` from PQ, and by one before.
    let s := if .pq ≤ fork then max 1 scale else 1
    -- The balance gains at most its base reward times `s` times the sum of flag weights over 64.
    --
    -- That is scaled by the ratio of two balances.
    --
    -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
    ((after.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((state.balances.data[j]?).map (·.toNat)).getD 0 +
          base * s * (if .pq ≤ fork then 56 else 54) * num /
            (WEIGHT_DENOMINATOR.toNat * den) ∧
      -- It loses at most its base reward times `s`, plus its inactivity penalty at its score.
      --
      -- The orbit does not scale the inactivity penalty.
      ((state.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((after.balances.data[j]?).map (·.toNat)).getD 0 + base * s + effective j * score /
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  intro inc effective total num den score s
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact ⟨Nat.le_add_right _ _, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
  obtain ⟨raw, flagDeltas, inactivityDeltas, flagged, scaledOk, unscaled, penalized, balances⟩ :=
    processRewardsAndPenalties_balances_of_altair altair genesis computed
  have finRange : List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  rw [finRange] at flagged
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at flagged
  obtain ⟨⟨sourceRewards, sourcePenalties⟩, sourceOk, _, ⟨⟨targetRewards, targetPenalties⟩,
    targetOk, _, ⟨⟨headRewards, headPenalties⟩, headOk, _, rfl, rfl⟩, rfl⟩, rfl⟩ := flagged
  -- From PQ each flag's deltas are scaled for the orbit, once per occurrence; before, they stay.
  obtain ⟨sourceScaled, targetScaled, headScaled, rfl, sourceAt, targetAt, headAt⟩ :
      ∃ a b c : RewardsAndPenalties, flagDeltas = [a, b, c] ∧
        (∀ j, (a.rewards.getD j 0).toNat = orbitScaleAt state j (sourceRewards.getD j 0).toNat ∧
          (a.penalties.getD j 0).toNat = orbitScaleAt state j (sourcePenalties.getD j 0).toNat) ∧
        (∀ j, (b.rewards.getD j 0).toNat = orbitScaleAt state j (targetRewards.getD j 0).toNat ∧
          (b.penalties.getD j 0).toNat = orbitScaleAt state j (targetPenalties.getD j 0).toNat) ∧
        (∀ j, (c.rewards.getD j 0).toNat = orbitScaleAt state j (headRewards.getD j 0).toNat ∧
          (c.penalties.getD j 0).toNat = orbitScaleAt state j (headPenalties.getD j 0).toNat) := by
    by_cases pq : .pq ≤ fork
    · have mapped := scaledOk pq
      simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at mapped
      obtain ⟨a, aOk, _, ⟨b, bOk, _, ⟨c, cOk, _, rfl, rfl⟩, rfl⟩, rfl⟩ := mapped
      exact ⟨a, b, c, rfl, scaleOrbitDeltas_getD aOk, scaleOrbitDeltas_getD bOk,
        scaleOrbitDeltas_getD cOk⟩
    · rw [unscaled pq]
      have same := orbitScaleAt_of_lt (state := state) (Nat.lt_of_not_le pq)
      exact ⟨_, _, _, rfl, fun j => by simp [same], fun j => by simp [same],
        fun j => by simp [same]⟩
  -- Each scaled delta is at most its raw delta times `s`.
  have orbitLe (x : ℕ) : orbitScaleAt state j x ≤ x * s :=
    orbitScaleAt_le_mul fit x
  have scaleBound {x y D B : ℕ} (w : ℕ) (scaled : y ≤ x * s) (raw : x * D ≤ w * B) :
      y * D ≤ w * (B * s) :=
    calc y * D ≤ x * s * D := Nat.mul_le_mul_right _ scaled
      _ = x * D * s := Nat.mul_right_comm _ _ _
      _ ≤ w * B * s := Nat.mul_le_mul_right _ raw
      _ = w * (B * s) := Nat.mul_assoc _ _ _
  obtain ⟨inactivityRewards, inactivityPenalties⟩ := inactivityDeltas
  -- A missing balance stays missing, and both sides read zero.
  rcases found : state.balances.data[j]? with _ | balance
  · rw [(balances j).1 inside, found]
    simp
  have fits := (balances j).2.1 inside balance found
  rw [(balances j).1 inside, found]
  obtain ⟨up, down⟩ := foldlM_deltas_bounds fits
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, getInactivityPenaltyDeltas_rewards penalized,
    UInt64.toNat_zero] at up down
  simp only [Option.map_some, Option.getD_some, List.cons_append, List.nil_append]
  -- The reads of the deltas: the participants, the total and the base reward.
  obtain ⟨source, sourceBalance, total', baseTotal, sourceOk', sourceWeighed, totalOk, baseOk,
    sourceFacts⟩ := getFlagIndexDeltas_getD within.indexable sourceOk
  obtain ⟨target, targetBalance, total'', baseTotal', targetOk', targetWeighed, totalOk', baseOk',
    targetFacts⟩ := getFlagIndexDeltas_getD within.indexable targetOk
  obtain ⟨head, headBalance, total''', baseTotal'', headOk', headWeighed, totalOk'', baseOk'',
    headFacts⟩ := getFlagIndexDeltas_getD within.indexable headOk
  obtain rfl : total' = total'' := Except.ok.inj (totalOk.symm.trans totalOk')
  obtain rfl : total' = total''' := Except.ok.inj (totalOk.symm.trans totalOk'')
  obtain rfl : baseTotal = baseTotal' := Except.ok.inj (baseOk.symm.trans baseOk')
  obtain rfl : baseTotal = baseTotal'' := Except.ok.inj (baseOk.symm.trans baseOk'')
  have totalValue : total'.toNat = total := flagRewardBalance_toNat totalOk
  -- A base reward at the validator is at most `base`, as the premise says.
  have baseBound {base' : Gwei} (read : getBaseReward state baseTotal j.toUInt64 = .ok base') :
      base'.toNat ≤ base :=
    based baseTotal base' baseOk read
  -- Each participant set lies in the previous epoch, so it weighs at most the numerator.
  have numerator {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {participants : List ValidatorIndex}
      {weight : Gwei}
      (listed : getUnslashedParticipatingIndices state altair flag.val.toUInt64
        (getPreviousEpoch state) = .ok participants)
      (weighed : getTotalBalance state participants = .ok weight) :
      weight.toNat / inc ≤ num :=
    getTotalBalance_increments_le within prevActive weighed
        fun index member => (mem_getUnslashedParticipatingIndices listed index member).1
  -- One flag earns at most its weight of the base reward, scaled by the two balances.
  have flagReward {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length}
      {participants : List ValidatorIndex}
      {weight : Gwei} {reward : Nat}
      (listed : getUnslashedParticipatingIndices state altair flag.val.toUInt64
        (getPreviousEpoch state) = .ok participants)
      (weighed : getTotalBalance state participants = .ok weight)
      {base' : Gwei} (based : getBaseReward state baseTotal j.toUInt64 = .ok base') {leak : Bool}
      (value : reward = if leak then 0 else
        base'.toNat * (participationFlagWeight fork flag).toNat * (weight.toNat / inc) /
          (total'.toNat / inc * WEIGHT_DENOMINATOR.toNat)) :
      reward * (WEIGHT_DENOMINATOR.toNat * den) ≤
        (participationFlagWeight fork flag).toNat * (base * num) := by
    subst value
    rw [totalValue]
    split
    · simp
    rcases Nat.eq_zero_or_pos (total / inc) with zero | positive
    · simp [zero]
    have same : den = total / inc := Nat.max_eq_right positive
    rw [same, Nat.mul_comm WEIGHT_DENOMINATOR.toNat]
    refine (Nat.div_mul_le_self _ _).trans ?_
    calc base'.toNat * (participationFlagWeight fork flag).toNat * (weight.toNat / inc)
        ≤ base * (participationFlagWeight fork flag).toNat * num :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (baseBound based)) (numerator listed weighed)
      _ = (participationFlagWeight fork flag).toNat * (base * num) := by ac_rfl
  -- The reward and the penalty of one flag at the validator.
  have flagUp {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
      {participants : List ValidatorIndex} {weight : Gwei}
      (listed : getUnslashedParticipatingIndices state altair flag.val.toUInt64
        (getPreviousEpoch state) = .ok participants)
      (weighed : getTotalBalance state participants = .ok weight)
      (facts : ∀ j (inside : j < state.validators.data.size), ∃ eligible,
        eligibleAtPosition state state.validators.data[j] j = eligible ∧
        (eligible = false → rewards.getD j 0 = 0 ∧ penalties.getD j 0 = 0) ∧
        (eligible = true → ∃ base, getBaseReward state baseTotal j.toUInt64 = .ok base ∧
          (j.toUInt64 ∈ participants → ∃ leak, isInInactivityLeak state = .ok leak ∧
            (rewards.getD j 0).toNat = (if leak then 0 else
              base.toNat * (participationFlagWeight fork flag).toNat *
                (weight.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
                (total'.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
                  WEIGHT_DENOMINATOR.toNat)) ∧
            penalties.getD j 0 = 0) ∧
          (j.toUInt64 ∉ participants → rewards.getD j 0 = 0 ∧
            (penalties.getD j 0).toNat = (if flag.val.toUInt64 = TIMELY_HEAD_FLAG_INDEX then 0
              else base.toNat * (participationFlagWeight fork flag).toNat /
                WEIGHT_DENOMINATOR.toNat)))) :
      (rewards.getD j 0).toNat * (WEIGHT_DENOMINATOR.toNat * den) ≤
          (participationFlagWeight fork flag).toNat * (base * num) ∧
        (penalties.getD j 0).toNat * WEIGHT_DENOMINATOR.toNat ≤
          (participationFlagWeight fork flag).toNat * base := by
    obtain ⟨eligible, -, no, yes⟩ := facts j inside
    cases eligible with
    | false => simp [(no rfl).1, (no rfl).2]
    | true =>
      obtain ⟨base', based, present, absent⟩ := yes rfl
      by_cases member : j.toUInt64 ∈ participants
      · obtain ⟨leak, -, reward, penalty⟩ := present member
        exact ⟨flagReward listed weighed based reward, by simp [penalty]⟩
      · refine ⟨by simp [(absent member).1], ?_⟩
        -- A missed flag costs at most its weight of the base reward.
        rw [(absent member).2]
        split
        · simp
        · calc base'.toNat * (participationFlagWeight fork flag).toNat / WEIGHT_DENOMINATOR.toNat *
                WEIGHT_DENOMINATOR.toNat ≤
                base'.toNat * (participationFlagWeight fork flag).toNat :=
              Nat.div_mul_le_self _ _
            _ ≤ base * (participationFlagWeight fork flag).toNat :=
              Nat.mul_le_mul_right _ (baseBound based)
            _ = (participationFlagWeight fork flag).toNat * base := Nat.mul_comm _ _
  obtain ⟨sourceUp, sourceDown⟩ := flagUp sourceOk' sourceWeighed sourceFacts
  obtain ⟨targetUp, targetDown⟩ := flagUp targetOk' targetWeighed targetFacts
  obtain ⟨headUp, headDown⟩ := flagUp headOk' headWeighed headFacts
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  -- The inactivity penalty is at most the effective balance times the score, scaled down.
  have inactivityLe : (inactivityPenalties.getD j 0).toNat ≤ effective j * score /
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
    obtain ⟨matching, -, facts⟩ :=
      getInactivityPenaltyDeltas_getD_of_altair altair within.indexable penalized
    obtain ⟨eligible, -, -, exempt, paid⟩ := facts j inside
    by_cases pays : eligible = true ∧ j.toUInt64 ∉ matching
    · obtain ⟨current, found, penalty⟩ := paid pays.1 pays.2
      have read : effective j = state.validators.data[j].effectiveBalance.toNat := by
        simp [effective, Array.getElem?_eq_getElem inside]
      have scoreRead : score = current.toNat := by
        show (((state.inactivityScores altair).data[j]?).map (·.toNat)).getD 0 = _
        rw [found]
        rfl
      rw [penalty, read, scoreRead]
    · rw [exempt (by
        cases eligible
        · exact .inl rfl
        · exact .inr (Classical.not_not.mp fun out => pays ⟨rfl, out⟩))]
      exact Nat.zero_le _
  -- Each scaled flag delta is at most its raw bound times `s`.
  have sourceUp' := scaleBound _ ((sourceAt j).1.trans_le (orbitLe _)) sourceUp
  have targetUp' := scaleBound _ ((targetAt j).1.trans_le (orbitLe _)) targetUp
  have headUp' := scaleBound _ ((headAt j).1.trans_le (orbitLe _)) headUp
  have sourceDown' := scaleBound _ ((sourceAt j).2.trans_le (orbitLe _)) sourceDown
  have targetDown' := scaleBound _ ((targetAt j).2.trans_le (orbitLe _)) targetDown
  have headDown' := scaleBound _ ((headAt j).2.trans_le (orbitLe _)) headDown
  simp only [denominator] at sourceUp' targetUp' headUp' sourceDown' targetDown' headDown' ⊢
  have w0 : (participationFlagWeight fork ⟨0, by decide⟩).toNat =
      (if .pq ≤ fork then 15 else 14) := by
    by_cases pq : .pq ≤ fork <;> simp only [participationFlagWeight, pq, ↓reduceIte] <;> rfl
  have w1 : (participationFlagWeight fork ⟨1, by decide⟩).toNat = 26 := by
    by_cases pq : .pq ≤ fork <;> simp only [participationFlagWeight, pq, ↓reduceIte] <;> rfl
  have w2 : (participationFlagWeight fork ⟨2, by decide⟩).toNat =
      (if .pq ≤ fork then 15 else 14) := by
    by_cases pq : .pq ≤ fork <;> simp only [participationFlagWeight, pq, ↓reduceIte] <;> rfl
  rw [w0] at sourceUp' sourceDown'
  rw [w1] at targetUp' targetDown'
  rw [w2] at headUp' headDown'
  have divisor : 0 < 64 * den := Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le Nat.one_pos
    (Nat.le_max_left _ _))
  constructor
  · -- The three flag rewards, in units of the common divisor, add up to the weight sum.
    have sum : ((sourceScaled.rewards.getD j 0).toNat + (targetScaled.rewards.getD j 0).toNat +
        (headScaled.rewards.getD j 0).toNat) * (64 * den) ≤
          (if .pq ≤ fork then 56 else 54) * (base * num * s) := by
      rw [Nat.add_mul, Nat.add_mul]
      by_cases pq : .pq ≤ fork <;>
        simp only [pq, ↓reduceIte] at sourceUp' headUp' ⊢ <;>
        omega
    have := (Nat.le_div_iff_mul_le divisor).mpr sum
    have order : base * s * (if .pq ≤ fork then 56 else 54) * num =
        (if .pq ≤ fork then 56 else 54) * (base * num * s) := by ac_rfl
    rw [order]
    omega
  · by_cases pq : .pq ≤ fork <;>
      simp only [pq, ↓reduceIte] at sourceDown' headDown' <;>
      omega

/-- From Altair, rewards after the score update move a balance within an envelope read before it. -/
theorem processRewardsAndPenalties_balance_le_of_inactivityUpdates
    {fork : Fork}
    -- The fork is Altair or later.
    {state scored after : BeaconState preset fork} (altair : .altair ≤ fork)
    -- The registry of `state` is within its limit.
    (within : state.RegistryWithinLimit)
    -- From PQ each member of the previous attesting set is active in the previous epoch.
    (prevActive : ∀ pq : .pq ≤ fork, ∀ set,
      getAttestingSet state pq (getPreviousEpoch state) = .ok set →
        ∀ index ∈ set.members, ∀ v, state.validators.data[index.toNat]? = some v →
          isActiveValidator v (getPreviousEpoch state) = true)
    -- The update of the inactivity scores takes `state` to `scored`.
    (updated : processInactivityUpdates config state altair = .ok scored)
    -- The rewards and penalties take `scored` to `after`.
    (computed : processRewardsAndPenalties config scored = .ok after)
    -- The index `j` is a position of the registry.
    (j : Nat) (inside : j < state.validators.data.size)
    -- From PQ a previous orbit that names `j` names it once, with `C ≤ max 1 scale · K`.
    {scale : ℕ} (fit : ∀ pq : .pq ≤ fork, ∀ set,
      getAttestingSet state pq (getPreviousEpoch state) = .ok set →
        0 < set.orbit.data.toList.countP (·.toNat == j) →
          set.orbit.data.toList.countP (·.toNat == j) = 1 ∧
            set.orbitCandidateCount.toNat ≤ max 1 scale * set.orbit.data.size)
    -- The number `base` bounds each successful read of the base reward of `j`, before the update.
    {base : ℕ} (based : ∀ total reward, getBaseRewardTotal config state = .ok total →
      getBaseReward state total j.toUInt64 = .ok reward → reward.toNat ≤ base) :
    -- The increment is `inc`; the envelope reads only `state`, before the update of the scores.
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    -- The effective balance at position `i` is that of its validator, or zero past the registry.
    let effective (i : Nat) := ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0
    -- The flag denominator is `total`, at least one increment, and a successful read returns it.
    let total := flagBalanceTotal state
    -- The numerator is the previous active effective balance, in increments and at least one.
    let num := max 1 ((∑ i ∈ (Finset.range state.validators.data.size).filter
      (fun i => isActiveAt state (getPreviousEpoch state) i = true), effective i) / inc)
    -- The denominator is `total`, in increments and at least one.
    let den := max 1 (total / inc)
    -- The score is the inactivity score of `j` before the update, or zero past the scores.
    let score := (((state.inactivityScores altair).data[j]?).map (·.toNat)).getD 0
    -- The orbit scales each flag delta by at most `max 1 scale` from PQ, and by one before.
    let s := if .pq ≤ fork then max 1 scale else 1
    -- The balance gains at most its base reward times `s` times the sum of flag weights over 64.
    --
    -- That is scaled by the ratio of two balances.
    --
    -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
    ((after.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((state.balances.data[j]?).map (·.toNat)).getD 0 +
          base * s * (if .pq ≤ fork then 56 else 54) * num /
            (WEIGHT_DENOMINATOR.toNat * den) ∧
      -- The balance loses at most its base reward times `s`, and its inactivity penalty.
      --
      -- The orbit does not scale the inactivity penalty.
      ((state.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((after.balances.data[j]?).map (·.toNat)).getD 0 + base * s +
          -- The inactivity penalty reads the score before the update plus the score bias.
          effective j * (score + config.INACTIVITY_SCORE_BIAS.toNat) /
            (config.INACTIVITY_SCORE_BIAS.toNat *
              (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  dsimp only
  -- The update keeps the registry, the balances and the slot.
  have frame := processInactivityUpdates_frame updated
  have validators : scored.validators = state.validators := by rw [frame]
  have balances : scored.balances = state.balances := by rw [frame]
  have current : getCurrentEpoch scored = getCurrentEpoch state := by
    simp only [getCurrentEpoch, show scored.slot = state.slot by rw [frame]]
  have previous : getPreviousEpoch scored = getPreviousEpoch state := by
    unfold getPreviousEpoch
    rw [current]
  have active (epoch : Epoch) (i : Nat) : isActiveAt scored epoch i = isActiveAt state epoch i := by
    simp only [isActiveAt, validators]
  -- The update keeps the attester records too, so the active total stays.
  have total : flagBalanceTotal scored = flagBalanceTotal state := by
    rw [frame]
    rfl
  -- The update raises the score of the validator by at most the score bias.
  have raised : (((scored.inactivityScores altair).data[j]?).map (·.toNat)).getD 0 ≤
      (((state.inactivityScores altair).data[j]?).map (·.toNat)).getD 0 +
        config.INACTIVITY_SCORE_BIAS.toNat := by
    by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
    · unfold processInactivityUpdates at updated
      simp only [genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at updated
      subst updated
      exact Nat.le_add_right _ _
    obtain ⟨eligible, -, unlisted, listed⟩ := processInactivityUpdates_scores genesis updated
    by_cases named : ∃ index ∈ eligible, index.toNat = j
    · obtain ⟨index, member, rfl⟩ := named
      obtain ⟨hitters, leak, score, score', -, -, before, after, value⟩ := listed index member
      rw [before, after]
      simp only [Option.map_some, Option.getD_some]
      split at value <;> split at value <;> omega
    · rw [unlisted j fun index member same => named ⟨index, member, same⟩]
      exact Nat.le_add_right _ _
  have within' : scored.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [validators]
    exact within
  -- The update keeps the registry and the slot, so the reads of the base reward stay.
  have totalSame : getBaseRewardTotal config scored = getBaseRewardTotal config state := by
    rw [frame]
    rfl
  have baseSame (t : Gwei) :
      getBaseReward scored t j.toUInt64 = getBaseReward state t j.toUInt64 := by
    unfold getBaseReward getValidator
    simp only [validators]
  -- The update keeps the attesting sets, the registry and the slot, so their facts stay.
  have prevActive' : ∀ pq : .pq ≤ fork, ∀ set,
      getAttestingSet scored pq (getPreviousEpoch scored) = .ok set →
      ∀ index ∈ set.members, ∀ v, scored.validators.data[index.toNat]? = some v →
        isActiveValidator v (getPreviousEpoch scored) = true := by
    rw [frame]
    exact prevActive
  have fit' : ∀ pq : .pq ≤ fork, ∀ set,
      getAttestingSet scored pq (getPreviousEpoch scored) = .ok set →
      0 < set.orbit.data.toList.countP (·.toNat == j) →
        set.orbit.data.toList.countP (·.toNat == j) = 1 ∧
          set.orbitCandidateCount.toNat ≤ max 1 scale * set.orbit.data.size := by
    rw [frame]
    exact fit
  have core := processRewardsAndPenalties_balance_le_of_altair altair within' prevActive'
    computed j (by rw [validators]; exact inside) fit' (base := base)
    fun t reward totalOk read => based t reward (totalSame ▸ totalOk) (baseSame t ▸ read)
  dsimp only at core
  simp only [active, total, previous, validators, balances] at core
  obtain ⟨up, down⟩ := core
  exact ⟨up, down.trans (Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul_left _ raised)) _)⟩

/-- Before PQ, the rewards pass after the score update moves one balance within an envelope.

That envelope is the unscaled one, read before that update.

No attesting set is read before PQ, so the orbit scales nothing. -/
theorem processRewardsAndPenalties_balance_le_of_inactivityUpdates_of_lt_pq
    {fork : Fork}
    {state scored after : BeaconState preset fork} (altair : .altair ≤ fork) (before : fork < .pq)
    (within : state.RegistryWithinLimit)
    (updated : processInactivityUpdates config state altair = .ok scored)
    (computed : processRewardsAndPenalties config scored = .ok after)
    (j : Nat) (inside : j < state.validators.data.size)
    {base : ℕ} (based : ∀ total reward, getBaseRewardTotal config state = .ok total →
      getBaseReward state total j.toUInt64 = .ok reward → reward.toNat ≤ base) :
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let effective (i : Nat) := ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0
    let total := activeBalanceTotal state
    let num := max 1 ((∑ i ∈ (Finset.range state.validators.data.size).filter
      (fun i => isActiveAt state (getPreviousEpoch state) i = true), effective i) / inc)
    let den := max 1 (total / inc)
    let score := (((state.inactivityScores altair).data[j]?).map (·.toNat)).getD 0
    ((after.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((state.balances.data[j]?).map (·.toNat)).getD 0 +
          base * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum * num /
            (WEIGHT_DENOMINATOR.toNat * den) ∧
      ((state.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((after.balances.data[j]?).map (·.toNat)).getD 0 + base +
          effective j * (score + config.INACTIVITY_SCORE_BIAS.toNat) /
            (config.INACTIVITY_SCORE_BIAS.toNat *
              (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  have bound := processRewardsAndPenalties_balance_le_of_inactivityUpdates altair within
    (fun pq => absurd pq (Nat.not_le_of_lt before)) updated computed j inside (scale := 1)
    (fun pq => absurd pq (Nat.not_le_of_lt before)) based
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  have weights : (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum = 54 := by decide
  simpa only [flagBalanceTotal, notPq, ↓reduceIte, Nat.mul_one, weights] using bound

/-- From Altair, the rewards pass after the score update moves one balance within an envelope.

From PQ the envelope is scaled by `max 1 scale`.

That needs well-formed attesting sets and `OrbitScaleFit`.

Well-formed sets give an orbit without repeats and active members; the fit gives `C ≤ scale · K`.
-/
theorem processRewardsAndPenalties_balance_le_of_inactivityUpdates_of_orbitScaleFit
    {fork : Fork}
    {state scored after : BeaconState preset fork} (altair : .altair ≤ fork)
    (within : state.RegistryWithinLimit) (wellFormed : AttestingSetsWellFormed state)
    {scale : ℕ} (fit : ∀ pq : .pq ≤ fork, OrbitScaleFit state pq scale)
    (updated : processInactivityUpdates config state altair = .ok scored)
    (computed : processRewardsAndPenalties config scored = .ok after)
    (j : Nat) (inside : j < state.validators.data.size)
    {base : ℕ} (based : ∀ total reward, getBaseRewardTotal config state = .ok total →
      getBaseReward state total j.toUInt64 = .ok reward → reward.toNat ≤ base) :
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let effective (i : Nat) := ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0
    let total := flagBalanceTotal state
    let num := max 1 ((∑ i ∈ (Finset.range state.validators.data.size).filter
      (fun i => isActiveAt state (getPreviousEpoch state) i = true), effective i) / inc)
    let den := max 1 (total / inc)
    let score := (((state.inactivityScores altair).data[j]?).map (·.toNat)).getD 0
    let s := if .pq ≤ fork then max 1 scale else 1
    ((after.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((state.balances.data[j]?).map (·.toNat)).getD 0 +
          base * s * (if .pq ≤ fork then 56 else 54) * num /
            (WEIGHT_DENOMINATOR.toNat * den) ∧
      ((state.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((after.balances.data[j]?).map (·.toNat)).getD 0 + base * s +
          effective j * (score + config.INACTIVITY_SCORE_BIAS.toNat) /
            (config.INACTIVITY_SCORE_BIAS.toNat *
              (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) :=
  processRewardsAndPenalties_balance_le_of_inactivityUpdates altair within
    (fun pq set read index member v found =>
      wellFormed.active pq (getPreviousEpoch state) set read index member v found)
    updated computed j inside
    (fun pq set read hit => by
      obtain ⟨nodup, -⟩ := wellFormed.orbit pq read
      obtain ⟨-, -, scaled⟩ := fit pq set read
      -- No repeats: at most one orbit entry names `j`.
      have once : set.orbit.data.toList.countP (·.toNat == j) ≤ 1 := by
        refine Nat.le_trans ?_ (List.nodup_iff_count_le_one.mp nodup j.toUInt64)
        refine List.countP_mono_left fun index _ named => ?_
        rw [beq_iff_eq] at named
        subst named
        simp
      exact ⟨by omega, scaled.trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))⟩)
    based

/-- Take a run that ends one epoch after it starts.

It stays in its first epoch up to one slot, and in the next epoch after that slot. -/
theorem Run.split_next {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch x.state).toNat + 1) :
    ∃ (z z' : ForkedBeaconState preset) (_ : Run config checks x z)
      (_ : advanceSlotAcross config checks z = .ok z') (_ : Run config checks z' y),
      getCurrentEpoch z.state = getCurrentEpoch x.state ∧
      getCurrentEpoch z'.state = getCurrentEpoch y.state := by
  obtain ⟨z, z', pre, slot, post, -, first, second⟩ :=
    run.cross_split (getCurrentEpoch x.state).toNat (Nat.le_refl _) (by omega)
  exact ⟨z, z', pre, slot, post, UInt64.toNat_inj.mp first,
    UInt64.toNat_inj.mp (second.trans next.symm)⟩

/-- A run inside one epoch keeps its fork.

No upgrade comes before the first slot of an epoch. -/
theorem Run.fork_eq_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.fork = x.fork := by
  induction tail with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have low := currentEpoch_le_of_chainSteps pre.chainSteps
    have high := step.chainStep.currentEpoch_le
    have midEpoch : getCurrentEpoch middle.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (same ▸ high) low
    have prior := ih midEpoch
    cases step with
    | block engine signed due ok => exact prior
    | slot ok =>
      obtain ⟨cached, next, -, rfl⟩ := advanceSlotAcross_of_same_epoch ok (same.trans midEpoch.symm)
      exact prior

/-- From Izar, a run within one epoch keeps the size of the registry.

An Izar block adds no validator, and only the end of an epoch applies pending deposits. -/
theorem Run.validators_size_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (izar : .izar ≤ x.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.state.validators.data.size = x.state.validators.data.size := by
  refine Run.induction_of_same_epoch
    (fun z _ => z.state.validators.data.size = x.state.validators.data.size) rfl ?_ ?_ tail same
  · intro _ _ _ _ _ _ ok pre prior
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact (processBlock_validators_size_of_izar
      (Nat.le_trans izar (fork_le_of_chainSteps pre.chainSteps)) run.processedOk).trans prior
  · intro _ _ _ _ _ _ lastEq cachedOk _ prior
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior

/-- A run inside one epoch keeps the current justified checkpoint and the justification bits. -/
theorem Run.justification_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.state.currentJustifiedCheckpoint = x.state.currentJustifiedCheckpoint ∧
      y.state.justificationBits = x.state.justificationBits :=
  Run.induction_of_same_epoch
    (motive := fun w _ => w.state.currentJustifiedCheckpoint = x.state.currentJustifiedCheckpoint ∧
      w.state.justificationBits = x.state.justificationBits)
    ⟨rfl, rfl⟩
    (fun _ _ _ ok _ ih => by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have frame := frame_processBlock run.processedOk
      exact ⟨frame.currentJustified.trans ih.1, frame.justificationBits.trans ih.2⟩)
    (fun _ _ lastEq cachedOk _ ih => by
      subst lastEq
      obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
      subst cachedEq
      exact ih)
    tail same

/-- A run inside one epoch keeps the previous justified checkpoint. -/
theorem Run.previousJustified_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.state.previousJustifiedCheckpoint = x.state.previousJustifiedCheckpoint :=
  Run.induction_of_same_epoch
    (motive := fun w _ =>
      w.state.previousJustifiedCheckpoint = x.state.previousJustifiedCheckpoint)
    rfl
    (fun _ _ _ ok _ ih => by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      exact (frame_processBlock run.processedOk).previousJustified.trans ih)
    (fun _ _ lastEq cachedOk _ ih => by
      subst lastEq
      obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
      subst cachedEq
      exact ih)
    tail same

/-- Inside one epoch, from Altair and before PQ, the keys of the current sync committee stay.

Blocks keep the committee, and slots inside the epoch only cache the slot. -/
theorem Run.currentSyncCommittee_eq_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (during : .altair ≤ y.fork ∧ y.fork < .izar) (during' : .altair ≤ x.fork ∧ x.fork < .izar) :
    (y.state.currentSyncCommittee during).value.pubkeys.toList =
      (x.state.currentSyncCommittee during').value.pubkeys.toList :=
  tail.currentSyncCommittee_eq_of_same_period (by rw [same]) during during'

/-- The positions active in an epoch are the same in two registries when activity stays.

The later registry keeps the positions of the earlier one.

A position past them is inactive in both. -/
theorem activeFilter_eq {f g : Fork} {a : BeaconState preset f}
    {b : BeaconState preset g} {ep : Epoch} (active : ∀ i, isActiveAt b ep i = isActiveAt a ep i)
    (grows : a.validators.data.size ≤ b.validators.data.size) :
    (Finset.range b.validators.data.size).filter (fun i => isActiveAt b ep i = true) =
      (Finset.range a.validators.data.size).filter (fun i => isActiveAt a ep i = true) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, active]
  constructor
  · rintro ⟨-, hit⟩
    obtain ⟨v, found, -⟩ := isActiveAt_eq_true_iff.mp hit
    exact ⟨(Array.getElem?_eq_some_iff.mp found).1, hit⟩
  · rintro ⟨inside, hit⟩
    exact ⟨Nat.lt_of_lt_of_le inside grows, hit⟩

/-- The effective balances active in an epoch sum the same when three things stay.

These are activity in that epoch, the effective balances and the registry before. -/
theorem activeSum_eq {f h : Fork} {a : BeaconState preset f} {b : BeaconState preset h}
    {e : Epoch} (active : ∀ i, isActiveAt b e i = isActiveAt a e i) (kept : EffectiveKept a b)
    (grows : a.validators.data.size ≤ b.validators.data.size) :
    ∑ i ∈ (Finset.range b.validators.data.size).filter (fun i => isActiveAt b e i = true),
        ((b.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range a.validators.data.size).filter (fun i => isActiveAt a e i = true),
        ((a.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 := by
  rw [activeFilter_eq active grows]
  refine Finset.sum_congr rfl fun i member => ?_
  exact kept i (Finset.mem_range.mp (Finset.mem_filter.mp member).1)

/-- Take two states with the same keys of the current sync committee.

They also hold the same key at the position of a validator.

Then the seats of that validator read the same from both states. -/
theorem seats_eq {f h : Fork} {a : BeaconState preset f} {b : BeaconState preset h}
    (duringA : .altair ≤ f ∧ f < .izar) (duringB : .altair ≤ h ∧ h < .izar) {i : ℕ}
    (keys : (a.currentSyncCommittee duringA).value.pubkeys.toList =
      (b.currentSyncCommittee duringB).value.pubkeys.toList)
    (pub : (a.validators.data[i]?).map (·.pubkey) = (b.validators.data[i]?).map (·.pubkey)) :
    syncSeats a duringA.1 i = syncSeats b duringB.1 i := by
  unfold syncSeats
  rw [dite_eq_left duringA.2, dite_eq_left duringB.2]
  have any : ∀ (o : Option Validator) (key : Cryptography.Bls.BLSPubkey),
      o.any (·.pubkey == key) = (o.map (·.pubkey)).any (· == key) := by
    intro o key
    cases o <;> rfl
  rw [keys]
  congr 1
  refine List.filter_congr fun key _ => ?_
  rw [any, any, pub]

end EthLib.Consensus
