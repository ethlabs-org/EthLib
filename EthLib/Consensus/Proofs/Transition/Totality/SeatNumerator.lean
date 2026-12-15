module

public import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards

/-!
# Proofs: from PQ the seats bound each flag's numerator

From PQ the active validators of an epoch are the members of its attesting set.

`get_unslashed_participating_indices` keeps some of them.

So a flag of the previous epoch weighs at most the previous set.

That set has a core of at most `CORE_SIZE` and an orbit of at most `ORBIT_SIZE` validators.

The run's invariant `AttestingSetsSized` gives both.

Its members do not repeat, and each effective balance is at most the cap.

So a flag weighs at most `(CORE_SIZE + ORBIT_SIZE) * cap`, whatever the registry holds.

The reward of one increment is largest at the smallest total, one increment.

So the product that PQ `get_flag_index_deltas` checks before its division is at most

```text
    cap / INC * (INC * BRF / isqrt INC) * 26 * (max INC ((CORE_SIZE + ORBIT_SIZE) * cap) / INC)
```

On mainnet and minimal that is 2048 * 2023907 * 26 * 16777216, about 1.81 * 10^18, below `2^64`.

The size comes from the run's invariant, not from the bound of the SSZ list, 16384.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The seat bound on a flag's balance: the most that a full previous set can weigh.

It is at least one increment, since `get_total_balance` never returns less. -/
def Preset.seatStake (preset : Preset) (config : Config) (cap : Nat) : Nat :=
  max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * cap)

/-- The bound on the product that PQ `get_flag_index_deltas` checks, at the seat bound.

The reward of one increment is taken at a total of one increment, and the weight at 26. -/
def Preset.seatNumerator (preset : Preset) (config : Config) (cap : Nat) : Nat :=
  cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) * 26 *
    (preset.seatStake config cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- A list whose entries are at most `c` sums to at most its length times `c`. -/
private theorem sum_le_length_mul {l : List Nat} {c : Nat} (each : ∀ x ∈ l, x ≤ c) :
    l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have head := each a List.mem_cons_self
    have tail := ih fun x member => each x (List.mem_cons_of_mem a member)
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- From PQ, the marked balance of a flag of the previous epoch is at most the seats at the cap.

The participants are members of the previous set.

It has at most `CORE_SIZE + ORBIT_SIZE` members, without repeats. -/
theorem sumMarked_participating_le_seats (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {altair : .altair ≤ fork} (wellFormed : AttestingSetsWellFormed state)
    (sized : AttestingSetsSized config state)
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state)) {cap : Nat}
    (capped : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat ≤ cap)
    {flagIndex : UInt64} {participating : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok participating) :
    sumMarked state.validators.data (markIndices state.validators.data.size participating) ≤
      (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * cap := by
  obtain ⟨previous, previousOk⟩ := previousHeld pq
  -- From PQ the active indices of the previous epoch are the members of its set.
  have members : getActiveValidatorIndices state (getPreviousEpoch state) = previous.members := by
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, previousOk]
  -- The participants, without repeats, are among the core and the orbit of the previous set.
  have drawn : participating.dedup ⊆ previous.core.data.toList ++ previous.orbit.data.toList :=
    fun index member => by
      have active := (mem_getUnslashedParticipatingIndices computed index
        (List.mem_dedup.mp member)).1
      rw [members] at active
      exact (List.mergeSort_perm _ _).subset active
  have inside : ∀ index ∈ participating.dedup, index.toNat < state.validators.data.size :=
    fun index member => wellFormed.inRange pq _ previous previousOk index
      ((List.mergeSort_perm _ _).symm.subset (drawn member))
  rw [markIndices_congr (second := participating.dedup) fun _ => List.mem_dedup.symm,
    sumMarked_markIndices_eq_sum state (List.nodup_dedup _) inside]
  -- Each participant weighs at most the cap.
  have each : ∀ x ∈ participating.dedup.map fun index => (effectiveBalanceOf state index).toNat,
      x ≤ cap := by
    intro x member
    obtain ⟨index, listed, rfl⟩ := List.mem_map.mp member
    have lt := inside index listed
    simp only [effectiveBalanceOf, Array.getElem?_eq_getElem lt, Option.map_some,
      Option.getD_some]
    exact capped _ (Array.getElem_mem lt)
  -- There are at most as many participants as members of the previous set.
  have count : participating.dedup.length ≤
      config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat := by
    have le := ((List.nodup_dedup participating).subperm drawn).length_le
    have bounds := sized pq _ previous previousOk
    simp only [List.length_append, Array.length_toList] at le
    omega
  have total := sum_le_length_mul each
  rw [List.length_map] at total
  exact total.trans (Nat.mul_le_mul_right _ count)

/-- From PQ, the total that the base reward reads is at least one increment.

It is a total balance, and `get_total_balance` never returns less. -/
theorem increment_le_getBaseRewardTotal (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {total : Gwei} (based : getBaseRewardTotal config state = .ok total) :
    preset.EFFECTIVE_BALANCE_INCREMENT ≤ total := by
  simp only [getBaseRewardTotal, pq, ↓reduceIte, getTotalActiveStake, bind, Except.bind]
    at based
  split at based
  · cases based
  · obtain ⟨-, -, rfl⟩ := getTotalBalance_ok_iff.mp based
    rw [UInt64.max_def]
    split
    · assumption
    · exact UInt64.le_refl _

/-- From PQ, each flag's checked numerator fits under the seat bound.

The state needs well-formed and sized sets, and the previous set held.

Each effective balance must be at most the cap.

The registry may be of any size.

The base reward total needs no floor above one increment. -/
theorem PqFlagNumeratorFits.of_seats (pq : .pq ≤ fork) {state : BeaconState preset fork}
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (wellFormed : AttestingSetsWellFormed state) (sized : AttestingSetsSized config state)
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state)) {cap : Nat}
    (capped : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat ≤ cap)
    (fits : preset.seatNumerator config cap < 2 ^ 64) :
    PqFlagNumeratorFits config state cap := by
  intro total per based rated altair flag indices p listed weighed
  -- The total is a total balance, so it is at least one increment.
  have low := increment_le_getBaseRewardTotal pq based
  obtain ⟨per', rated', perLe⟩ := getBaseRewardPerIncrement_le positive perIncrement low
  cases Except.ok.inj (rated.symm.trans rated')
  -- The flag weighs at most the seats at the cap, and at least one increment.
  obtain ⟨-, below, rfl⟩ := getTotalBalance_ok_iff.mp weighed
  have marked := sumMarked_participating_le_seats pq wellFormed sized previousHeld capped listed
  have increments : (max preset.EFFECTIVE_BALANCE_INCREMENT
      (sumMarked state.validators.data
        (markIndices state.validators.data.size indices)).toUInt64 /
      preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
      preset.seatStake config cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    rw [UInt64.toNat_div]
    apply Nat.div_le_div_right
    rw [UInt64.max_def]
    unfold Preset.seatStake
    split
    · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt below]
      omega
    · exact le_max_left _ _
  -- A weight is at most 26.
  have weights : ∀ (f : Base.Fork) (i : Fin PARTICIPATION_FLAG_WEIGHTS.length),
      (participationFlagWeight f i).toNat ≤ 26 := by
    intro f
    cases f <;> decide
  have weight := weights fork flag
  apply Nat.lt_of_le_of_lt _ fits
  unfold Preset.seatNumerator
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ perLe) weight) increments

/-- On mainnet the seat bound is 1,808,063,790,030,258,176 at the cap of 2048 ETH, below `2^64`.

It is 2048 increments, times 2,023,907 Gwei per increment, times 26, times 16,777,216 increments.
-/
theorem seatNumerator_mainnet :
    Preset.mainnet.seatNumerator Config.mainnet
      Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat < 2 ^ 64 := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.seatNumerator, Preset.seatStake, root]
  decide

/-- On minimal the seat bound is the same as on mainnet, below `2^64`. -/
theorem seatNumerator_minimal :
    Preset.minimal.seatNumerator Config.minimal
      Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat < 2 ^ 64 := by
  have root : (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.seatNumerator, Preset.seatStake, root]
  decide

end EthLib.Consensus
