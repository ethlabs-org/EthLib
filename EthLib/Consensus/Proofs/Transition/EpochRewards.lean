module

public import EthLib.Base.Proofs.List
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Participation
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Transition.EpochRewards
import Batteries.Data.UInt

/-!
# Proofs: rewards and penalties

These proofs state what the deltas of rewards and penalties hold, and how the step applies them.

From Altair the deltas of the flags and of inactivity follow these rules:

- A validator that did not set a flag earns no reward for it.
- A validator that set it pays no penalty for it, and nobody pays one for the head flag.
- An unslashed validator that set a flag in the previous epoch earns nothing for it in a leak.
- Otherwise it earns the weight of the flag in its base reward, scaled by the share that set it.
- The inactivity deltas hold no reward.
- A validator with a timely target pays no inactivity penalty.

Each set of deltas in turn adds the reward of each validator, then subtracts its penalty.

Each subtraction stops at zero.

From Altair the step raises the sum of the balances by a bounded amount.

It is at most 54/64 of the base reward per increment, for each active increment.

The Altair beacon chain specification sets the weights, §Constants, Incentivization weights.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- `update_core` reads the leak through `inInactivityLeak`.

That is the same test as `isInInactivityLeak` with an accessor error.

One succeeds with a value exactly when the other does. -/
theorem inInactivityLeak_eq_ok_iff {leak : Bool} :
    inInactivityLeak state = .ok leak ↔ isInInactivityLeak state = .ok leak := by
  unfold inInactivityLeak isInInactivityLeak getFinalityDelay
  cases subChecked (getPreviousEpoch state) state.finalizedCheckpoint.epoch <;>
    simp [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A reward entry can be read exactly at a position of the array. -/
theorem rewardEntry_ok_iff {α : Type} {entries : Array α} {i : Nat} {value : α} :
    rewardEntry entries i = .ok value ↔ entries[i]? = some value := by
  unfold rewardEntry
  split
  · rename_i inside
    simp [Array.getElem?_eq_getElem inside, pure, Except.pure]
  · rename_i outside
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside), bind_ok_iff, throw, throwThe,
      MonadExceptOf.throw]

/-- Inside the array, a read gives the entry, whatever default the lookup names. -/
theorem rewardEntry_of_lt {α : Type} {entries : Array α} {i : Nat}
    (inside : i < entries.size) (d : α) : rewardEntry entries i = .ok (entries.getD i d) := by
  rw [rewardEntry_ok_iff, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem inside]
  rfl

/-- Reading a reward entry and continuing requires an entry at that position. -/
theorem exists_rewardEntry {α : Type} {entries : Array α} {i : Nat}
    {P : α → Prop} (d : α) :
    (∃ x, rewardEntry entries i = .ok x ∧ P x) ↔ i < entries.size ∧ P (entries.getD i d) := by
  constructor
  · rintro ⟨x, ok, holds⟩
    have lt := (Array.getElem?_eq_some_iff.mp (rewardEntry_ok_iff.mp ok)).1
    rw [rewardEntry_of_lt lt d] at ok
    exact ⟨lt, Except.ok.inj ok ▸ holds⟩
  · exact fun ⟨lt, holds⟩ => ⟨_, rewardEntry_of_lt lt d, holds⟩

/-- Adding a delta keeps the entries at the other indices. -/
theorem addDelta_getD_of_ne {deltas result : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} (computed : addDelta deltas index amount = .ok result) {j : Nat}
    (other : j ≠ index.toNat) : result.getD j 0 = deltas.getD j 0 := by
  unfold addDelta at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    simp [Array.getD_eq_getD_getElem?, Ne.symm other]
  · cases computed

/-- Adding nothing keeps the deltas. -/
theorem addDelta_zero {deltas result : Array Gwei} {index : ValidatorIndex}
    (computed : addDelta deltas index 0 = .ok result) : result = deltas := by
  unfold addDelta at computed
  split at computed
  · rename_i inside
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨sum, ⟨_, value⟩, rfl⟩ := computed
    have same : sum = deltas[index.toNat] := UInt64.toNat_inj.mp (by simpa using value)
    subst same
    simp
  · cases computed

/-- Adding a delta adds its amount at its index. -/
theorem addDelta_getD_self {deltas result : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} (computed : addDelta deltas index amount = .ok result) :
    (result.getD index.toNat 0).toNat = (deltas.getD index.toNat 0).toNat + amount.toNat := by
  unfold addDelta at computed
  split at computed
  · rename_i inside
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨sum, ⟨_, value⟩, rfl⟩ := computed
    simp [Array.getD_eq_getD_getElem?, inside, value]
  · cases computed

/-- Adding an amount to the deltas succeeds when the index is inside and the sum fits. -/
theorem addDelta_exists_ok {deltas : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} (inside : index.toNat < deltas.size)
    (fits : (deltas.getD index.toNat 0).toNat + amount.toNat < 2 ^ 64) :
    ∃ result, addDelta deltas index amount = .ok result := by
  have entry : deltas.getD index.toNat 0 = deltas[index.toNat] := by
    simp [Array.getD_eq_getD_getElem?, inside]
  rw [entry] at fits
  refine ⟨deltas.set index.toNat (deltas[index.toNat] + amount) inside, ?_⟩
  simp only [addDelta, inside, ↓reduceDIte, liftAccessor, liftArith, addChecked_of_lt fits,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Adding an amount to the deltas succeeds exactly when the index is inside and the sum fits. -/
theorem addDelta_exists_ok_iff {deltas : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} :
    (∃ result, addDelta deltas index amount = .ok result) ↔ index.toNat < deltas.size ∧
      (deltas.getD index.toNat 0).toNat + amount.toNat < 2 ^ 64 := by
  refine ⟨fun ⟨result, added⟩ => ⟨?_, addDelta_getD_self added ▸ UInt64.toNat_lt _⟩,
    fun ⟨inside, fits⟩ => addDelta_exists_ok inside fits⟩
  unfold addDelta at added
  split at added
  · assumption
  · cases added

/-- Adding an amount to the deltas never divides by zero. -/
theorem addDelta_ne_divisionByZero {deltas : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} :
    addDelta deltas index amount ≠ .error (.accessor (.arith .divisionByZero)) := by
  unfold addDelta addChecked
  split
  · split <;> simp [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure]
  · simp [throw, throwThe, MonadExceptOf.throw]

/-- The proposer share of a base reward is that reward over the proposer reward quotient.

It fails exactly when that quotient is zero. -/
theorem proposerReward_ok_iff {base share : Gwei} :
    proposerReward preset base = .ok share ↔ preset.PROPOSER_REWARD_QUOTIENT ≠ 0 ∧
      share.toNat = base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat :=
  divChecked_ok_iff

/-- A validator whose vote does not match earns nothing for that kind of vote.

It pays the base reward instead. -/
theorem componentDelta_unmatched (state : BeaconState preset fork)
    (base attestingBalance totalActiveBalance : Gwei) :
    componentDelta state false base attestingBalance totalActiveBalance = .ok (0, base) := rfl

/-- A validator absent from the unslashed signers of some attestations earns nothing for them.

This holds in a leak and outside one. -/
theorem getAttestationComponentDeltas_absent {attestations : Array (PendingAttestation preset)}
    {rewards penalties : Array Gwei}
    (computed : getAttestationComponentDeltas state attestations = .ok { rewards, penalties })
    {attesters : List ValidatorIndex}
    (signers : getUnslashedAttestingIndices state attestations = .ok attesters) {index : Nat}
    (absent : ∀ attester ∈ attesters, attester.toNat ≠ index) : rewards.getD index 0 = 0 := by
  simp only [getAttestationComponentDeltas, bind_ok_iff, liftAccessor_ok, signers] at computed
  obtain ⟨_, _, _, found, _, _, eligible, _, folded⟩ := computed
  cases found
  have unmarked : (markIndices state.validators.data.size attesters).getD index false = false := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    split
    · simp only [Option.getD_some, List.any_eq_false, beq_iff_eq]
      exact fun attester member => absent attester member
    · rfl
  let P : RewardsAndPenalties → Prop := fun deltas =>
    ∀ j, (markIndices state.validators.data.size attesters).getD j false = false →
      deltas.rewards.getD j 0 = 0
  let zeros := Array.replicate state.validators.data.size (0 : Gwei)
  have start : P { rewards := zeros, penalties := zeros } := by
    intro j _
    simp [zeros, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have holds := foldlM_ok_invariant P (fun deltas index next before step => by
    obtain ⟨rewards, penalties⟩ := deltas
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨_, _, ⟨reward, penalty⟩, delta, newRewards, rewardsOk, _, _, rfl⟩ := step
    intro j unmarkedJ
    by_cases same : j = index.toNat
    · subst same
      rw [unmarkedJ] at delta
      rw [componentDelta_unmatched] at delta
      cases delta
      rw [addDelta_zero rewardsOk]
      exact before _ unmarkedJ
    · rw [addDelta_getD_of_ne rewardsOk same]
      exact before j unmarkedJ) start folded
  exact holds index unmarked

/-- A fold of steps that keep one entry of the deltas, from zeros, leaves that entry zero. -/
private theorem foldlM_getD_zero {step : RewardsAndPenalties → ValidatorIndex →
      Except TransitionError RewardsAndPenalties}
    -- A choice `pick` of the rewards or the penalties, and a position `j`.
    (pick : RewardsAndPenalties → Array Gwei) {j : Nat}
    -- Each step keeps the entry at `j` of the chosen deltas.
    (keeps : ∀ deltas index next, step deltas index = .ok next →
      (pick next).getD j 0 = (pick deltas).getD j 0)
    {indices : List ValidatorIndex} {start result : RewardsAndPenalties}
    -- The entry at `j` starts at zero.
    (zero : (pick start).getD j 0 = 0)
    -- The fold of the steps over `indices` takes `start` to `result`.
    (computed : indices.foldlM step start = .ok result) :
    -- The entry at `j` of `result` is zero.
    (pick result).getD j 0 = 0 :=
  foldlM_ok_invariant (fun deltas => (pick deltas).getD j 0 = 0)
    (fun deltas index next before done => (keeps deltas index next done).trans before) zero computed

/-- An array of zeros is zero at every index. -/
theorem replicate_getD_zero (size j : Nat) :
    (Array.replicate size (0 : Gwei)).getD j 0 = 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- One step of the flag deltas keeps the reward of a validator that did not set the flag.

It also keeps the reward at every index other than its own. -/
theorem addFlagDelta_reward {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : RewardsAndPenalties} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next)
    {j : Nat} (kept : participated.getD j false = false ∨ j ≠ index.toNat) :
    next.rewards.getD j 0 = deltas.rewards.getD j 0 := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · rename_i set
    have other : j ≠ index.toNat := by
      rcases kept with unset | other
      · exact fun same => by rw [same, set] at unset; cases unset
      · exact other
    simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, ok, rfl⟩ := computed
      exact addDelta_getD_of_ne ok other
  · split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, rfl⟩ := computed
      rfl

/-- One step of the flag deltas keeps the penalty of a validator that set the flag. -/
theorem addFlagDelta_penalty {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : RewardsAndPenalties} {index : ValidatorIndex}
    -- One step of the flag deltas at `index` takes `deltas` to `next`.
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next)
    -- The validator at position `j` set the flag.
    {j : Nat} (exempt : participated.getD j false = true ∨
      -- Or the flag is the head flag.
      flagIndex.val.toUInt64 = TIMELY_HEAD_FLAG_INDEX) :
    -- The penalty at `j` stays.
    next.penalties.getD j 0 = deltas.penalties.getD j 0 := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := computed
      rfl
  · rename_i unset
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · rename_i notHead
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, ok, rfl⟩ := computed
      refine addDelta_getD_of_ne ok fun same => ?_
      rcases exempt with set | head
      · rw [same] at set
        exact unset set
      · exact notHead head

/-- The deltas of a flag succeed exactly when the increment is not zero and its steps do. -/
theorem getFlagIndexDeltas_ok_iff {config : Config} {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {deltas : RewardsAndPenalties} :
    -- The deltas of the flag are `deltas` exactly when the facts below hold.
    getFlagIndexDeltas config state altair flagIndex = .ok deltas ↔
      ∃ participating participatingBalance total eligible,
        -- The active unslashed validators that set the flag are `participating`.
        getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok participating ∧
        -- Their balance is `participatingBalance`, and the balance that scales a flag is `total`.
        getTotalBalance state participating = .ok participatingBalance ∧
        flagRewardBalance state = .ok total ∧
        -- The base reward reads the total `baseTotal`.
        ∃ baseTotal, getBaseRewardTotal config state = .ok baseTotal ∧
        -- The increment is not zero.
        preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
        -- The eligible validators are `eligible`.
        getEligibleValidatorIndices state = .ok eligible ∧
        -- The steps of those validators, from zero entries, give the deltas.
        eligible.foldlM (addFlagDelta state flagIndex
            (markIndices state.validators.data.size participating) baseTotal
            (participatingBalance / preset.EFFECTIVE_BALANCE_INCREMENT)
            (total / preset.EFFECTIVE_BALANCE_INCREMENT))
          { rewards := Array.replicate state.validators.data.size 0
            penalties := Array.replicate state.validators.data.size 0 } = .ok deltas := by
  simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    divChecked_ok_iff_div_eq]
  constructor
  · rintro ⟨participating, flagged, balance, weighed, baseTotal, based, _, ⟨-, rfl⟩, total, active,
      _, ⟨increment, rfl⟩, eligible, listed, folded⟩
    exact ⟨participating, balance, total, eligible, flagged, weighed, active, baseTotal, based,
      increment, listed, folded⟩
  · rintro ⟨participating, balance, total, eligible, flagged, weighed, active, baseTotal, based,
      increment, listed, folded⟩
    exact ⟨participating, flagged, balance, weighed, baseTotal, based, _, ⟨increment, rfl⟩, total,
      active, _, ⟨increment, rfl⟩, eligible, listed, folded⟩

/-- With a zero increment, the deltas of a flag divide by zero once the balances are read. -/
theorem getFlagIndexDeltas_eq_of_increment_eq_zero {config : Config} {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {participating : List ValidatorIndex}
    {participatingBalance baseTotal : Gwei}
    -- The increment is zero.
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The active unslashed validators that set the flag are `participating`.
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    -- Their balance is `participatingBalance`.
    (weighed : getTotalBalance state participating = .ok participatingBalance)
    -- The base reward reads the total `baseTotal`.
    (based : getBaseRewardTotal config state = .ok baseTotal) :
    -- The deltas fail with a division by zero.
    getFlagIndexDeltas config state altair flagIndex =
      .error (.accessor (.arith .divisionByZero)) := by
  simp only [getFlagIndexDeltas, flagged, weighed, based, zero, divChecked, ↓reduceIte,
    liftAccessor, liftArith, Except.mapError, bind, Except.bind]

/-- From Altair, a validator without a flag in the previous epoch earns no reward for it. -/
theorem getFlagIndexDeltas_absent
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- The deltas of the flag are `rewards` and `penalties`, in a leak or outside one.
    (computed : getFlagIndexDeltas config state altair flagIndex = .ok { rewards, penalties })
    {participating : List ValidatorIndex}
    -- The active unslashed validators that set the flag in the previous epoch are `participating`.
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    -- No validator of `participating` is at position `index`.
    {index : Nat} (absent : ∀ participant ∈ participating, participant.toNat ≠ index) :
    -- The reward at `index` is zero.
    rewards.getD index 0 = 0 := by
  obtain ⟨_, _, _, _, found, -, -, -, -, _, _, folded⟩ := getFlagIndexDeltas_ok_iff.mp computed
  obtain rfl := Except.ok.inj (flagged.symm.trans found)
  have unset : (markIndices state.validators.data.size participating).getD index false = false := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    split
    · simp only [Option.getD_some, List.any_eq_false, beq_iff_eq]
      exact fun participant member => absent participant member
    · rfl
  exact foldlM_getD_zero RewardsAndPenalties.rewards
    (fun _ _ _ step => addFlagDelta_reward step (.inl unset)) (replicate_getD_zero _ _) folded

/-- From Altair, a validator that set a flag in the previous epoch pays no penalty for it. -/
theorem getFlagIndexDeltas_present
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- The deltas of the flag are `rewards` and `penalties`.
    (computed : getFlagIndexDeltas config state altair flagIndex = .ok { rewards, penalties })
    {participating : List ValidatorIndex}
    -- The active unslashed validators that set the flag in the previous epoch are `participating`.
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    -- The validator `index` is one of them.
    {index : ValidatorIndex} (present : index ∈ participating)
    -- It is a position of the registry.
    (inside : index.toNat < state.validators.data.size) :
    -- The penalty at `index` is zero.
    penalties.getD index.toNat 0 = 0 := by
  obtain ⟨_, _, _, _, found, -, -, -, -, _, _, folded⟩ := getFlagIndexDeltas_ok_iff.mp computed
  obtain rfl := Except.ok.inj (flagged.symm.trans found)
  have set : (markIndices state.validators.data.size participating).getD index.toNat false =
      true := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    simpa [inside] using ⟨index, present, rfl⟩
  exact foldlM_getD_zero RewardsAndPenalties.penalties
    (fun _ _ _ step => addFlagDelta_penalty step (.inl set)) (replicate_getD_zero _ _) folded

/-- From Altair, the head flag has no penalties. -/
theorem getFlagIndexDeltas_head {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    (computed : getFlagIndexDeltas config state altair flagIndex = .ok { rewards, penalties })
    (head : flagIndex.val.toUInt64 = TIMELY_HEAD_FLAG_INDEX) (j : Nat) :
    penalties.getD j 0 = 0 := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, folded⟩ := getFlagIndexDeltas_ok_iff.mp computed
  exact foldlM_getD_zero RewardsAndPenalties.penalties
    (fun _ _ _ step => addFlagDelta_penalty step (.inr head)) (replicate_getD_zero _ _) folded

/-- A step of the flag deltas that succeeds has a base reward for its validator. -/
theorem addFlagDelta_base {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : RewardsAndPenalties} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next) :
    ∃ base, getBaseReward state total index = .ok base := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨base, based, -⟩ := computed
  exact ⟨base, based⟩

/-- A step that succeeds at a validator that set the flag has a result for the leak check. -/
theorem addFlagDelta_leak {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : RewardsAndPenalties} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next)
    (set : participated.getD index.toNat false = true) :
    ∃ leak, isInInactivityLeak state = .ok leak := by
  obtain ⟨base, based⟩ := addFlagDelta_base computed
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff, liftAccessor_ok, based, set, Except.ok.injEq,
    exists_eq_left', ↓reduceIte] at computed
  obtain ⟨leak, leaked, -⟩ := computed
  exact ⟨leak, leaked⟩

/-- A flag-delta step at a validator that set the flag adds what it earns to its reward. -/
theorem addFlagDelta_reward_of_set {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements base : Gwei}
    {deltas next : RewardsAndPenalties} {index : ValidatorIndex} {leak : Bool}
    -- One step of the flag deltas at `index` takes `deltas` to `next`.
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next)
    -- The validator `index` set the flag.
    (set : participated.getD index.toNat false = true)
    -- Its base reward is `base`.
    (based : getBaseReward state total index = .ok base)
    -- The leak test reads `leak`.
    (leaking : isInInactivityLeak state = .ok leak) :
    -- The reward at `index` grows by nothing in a leak.
    (next.rewards.getD index.toNat 0).toNat = (deltas.rewards.getD index.toNat 0).toNat +
        if leak then 0 else
      -- Outside a leak it grows by `base * weight * participating / (active * denominator)`.
      base.toNat * (participationFlagWeight fork flagIndex).toNat * participatingIncrements.toNat /
        (activeIncrements.toNat * WEIGHT_DENOMINATOR.toNat) := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff, liftAccessor_ok, based, set, leaking, Except.ok.injEq,
    exists_eq_left', ↓reduceIte] at computed
  cases leak
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, ⟨_, scaledOk, numeratorOk⟩, _, denominatorOk, _, rewardOk, _, ok, rfl⟩ := computed
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Each checked step succeeded, so it gives the exact product or quotient.
    rw [addDelta_getD_self ok, (divChecked_ok_iff.mp rewardOk).2,
      (mulChecked_ok_iff.mp numeratorOk).2, (mulChecked_ok_iff.mp scaledOk).2,
      (mulChecked_ok_iff.mp denominatorOk).2]
  · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp

/-- A fold of the flag deltas over a list without a validator keeps the reward of that validator. -/
private theorem foldlM_addFlagDelta_reward_of_not_mem
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {participated : Array Bool}
    {total participatingIncrements activeIncrements : Gwei} {index : ValidatorIndex} :
    ∀ {indices : List ValidatorIndex} {start result : RewardsAndPenalties}, index ∉ indices →
      indices.foldlM (addFlagDelta state flagIndex participated total participatingIncrements
        activeIncrements) start = .ok result →
      result.rewards.getD index.toNat 0 = start.rewards.getD index.toNat 0
  | [], _, _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    rw [computed]
  | other :: rest, _, _, absent, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, computed⟩ := computed
    rw [List.mem_cons, not_or] at absent
    rw [foldlM_addFlagDelta_reward_of_not_mem absent.2 computed]
    exact addFlagDelta_reward first (.inr fun same => absent.1 (UInt64.toNat_inj.mp same))

/-- Whether `getEligibleValidatorIndices` keeps the validator at a position of the registry.

Before PQ, it keeps the validator when `isEligibleValidator` decides so for the previous epoch.

From PQ, it keeps the validator when the validator attests in the previous epoch.

It also keeps a slashed validator that is not yet withdrawable in the epoch that follows. -/
def eligibleAtPosition (state : BeaconState preset fork) (validator : Validator)
    (position : Nat) : Bool :=
  if .pq ≤ fork then
    (markIndices state.validators.data.size
        (getActiveValidatorIndices state (getPreviousEpoch state))).getD position false ||
      (validator.slashed &&
        decide ((getPreviousEpoch state).toNat + 1 < validator.withdrawableEpoch.toNat))
  else
    match isEligibleValidator fork (getPreviousEpoch state) validator with
    | .ok passes => passes
    | .error _ => false

/-- Before PQ, a position is eligible when `isEligibleValidator` decides so. -/
theorem eligibleAtPosition_of_lt (before : fork < .pq) (state : BeaconState preset fork)
    (validator : Validator) (position : Nat) :
    eligibleAtPosition state validator position =
      match isEligibleValidator fork (getPreviousEpoch state) validator with
      | .ok passes => passes
      | .error _ => false := by
  unfold eligibleAtPosition
  simp only [show ¬Fork.pq ≤ fork from Nat.not_le_of_lt before, ↓reduceIte]

/-- Each step of the computation keeps a position exactly when it is eligible.

A position it keeps then fits 64 bits. -/
private theorem getEligibleValidatorIndices_steps {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) :
    ∃ step : Validator × Nat → Except TransitionError (Option ValidatorIndex),
      state.validators.data.toList.zipIdx.filterMapM step = .ok eligible ∧
      ∀ entry image, step entry = .ok image →
        image = (if eligibleAtPosition state entry.1 entry.2 then some entry.2.toUInt64
          else none) ∧ (eligibleAtPosition state entry.1 entry.2 = true → entry.2 < 2 ^ 64) := by
  unfold getEligibleValidatorIndices at computed
  -- A kept position converts, so it is below `2^64` and is its own index.
  have keep {position : Nat} {image : Option ValidatorIndex}
      (rest : (do return some (← liftAccessor (liftArith (ofNatChecked position))) :
        Except TransitionError (Option ValidatorIndex)) = .ok image) :
      image = some position.toUInt64 ∧ position < 2 ^ 64 := by
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨index, converted, rfl⟩ := rest
    obtain ⟨small, same⟩ :=
      ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp converted))
    exact ⟨by rw [← same, Nat.toUInt64_eq, UInt64.ofNat_toNat], small⟩
  split at computed
  · rename_i pq
    -- The attesting set is read through the checked active indices, the pure list once read.
    obtain ⟨active, activeOk, computed⟩ := bind_ok_iff.mp computed
    obtain rfl := getActiveValidatorIndicesChecked_ok (liftAccessor_ok.mp activeOk)
    dsimp only at computed
    rw [zip_zipIdx_eq_map _ _ (size_markIndices _ _), filterMapM_map] at computed
    refine ⟨_, computed, fun ⟨validator, position⟩ image step => ?_⟩
    dsimp only [Function.comp_apply] at step ⊢
    -- The previous epoch is at most `2^64 - 2`, so one past it does not overflow.
    have previous := getPreviousEpoch_toNat state
    have below := (getCurrentEpoch state).toNat_lt
    have sum : (getPreviousEpoch state).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
      simp only [UInt64.toNat_one]; omega
    simp only [eligibleAtPosition, pq, ↓reduceIte]
    split at step
    · rename_i marked
      simp only [pure_bind, ↓reduceIte] at step
      obtain ⟨rfl, small⟩ := keep step
      simp [marked, small]
    · rename_i unmarked
      simp only [Bool.not_eq_true] at unmarked
      split at step
      · rename_i slashed
        obtain ⟨next, added, step⟩ := bind_ok_iff.mp step
        simp only [liftArith, addChecked_of_lt sum, liftAccessor, Except.mapError,
          Except.ok.injEq] at added
        subst added
        have bound : getPreviousEpoch state + 1 < validator.withdrawableEpoch ↔
            (getPreviousEpoch state).toNat + 1 < validator.withdrawableEpoch.toNat := by
          rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt sum, UInt64.toNat_one]
        simp only [pure_bind] at step
        simp only [unmarked, slashed, Bool.false_or, Bool.true_and, ← bound]
        split at step
        · rename_i passes
          obtain ⟨rfl, small⟩ := keep step
          simp [passes, small]
        · rename_i fails
          simp only [pure, Except.pure, Except.ok.injEq] at step
          simp [fails, ← step]
      · rename_i unslashed
        obtain ⟨_, chosen, step⟩ := bind_ok_iff.mp step
        cases chosen
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
        simp [unmarked, unslashed, ← step]
  · rename_i early
    refine ⟨_, computed, fun ⟨validator, position⟩ image step => ?_⟩
    dsimp only at step ⊢
    rw [eligibleAtPosition_of_lt (Nat.lt_of_not_le early)]
    obtain ⟨decided, tested, step⟩ := bind_ok_iff.mp step
    rw [tested]
    cases decided with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step ⊢
      exact ⟨step.symm, False.elim⟩
    | true =>
      simp only [↓reduceIte] at step ⊢
      obtain ⟨rfl, small⟩ := keep step
      exact ⟨rfl, fun _ => small⟩

/-- The eligible indices are the positions of the validators that are eligible. -/
theorem getEligibleValidatorIndices_eq {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) :
    eligible = state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if eligibleAtPosition state validator index then some index.toUInt64 else none := by
  obtain ⟨_, run, steps⟩ := getEligibleValidatorIndices_steps computed
  exact eq_filterMap_of_filterMapM_ok (fun entry _ image step => (steps entry image step).1.symm)
    run

/-- A successful computation leaves each eligible position below `2^64`. -/
theorem getEligibleValidatorIndices_fits {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) :
    ∀ entry ∈ state.validators.data.toList.zipIdx,
      eligibleAtPosition state entry.1 entry.2 = true → entry.2 < 2 ^ 64 := by
  intro entry member passes
  obtain ⟨_, run, steps⟩ := getEligibleValidatorIndices_steps computed
  obtain ⟨image, step⟩ := filterMapM_ok_of_mem run entry member
  exact (steps entry image step).2 passes

/-- The eligible indices increase strictly. -/
theorem getEligibleValidatorIndices_sorted {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) :
    eligible.Pairwise (· < ·) := by
  have fits := getEligibleValidatorIndices_fits computed
  rw [getEligibleValidatorIndices_eq computed]
  have base : state.validators.data.toList.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    have := List.pairwise_lt_range' (s := 0) (n := state.validators.data.toList.length)
    rw [← List.zipIdx_map_snd 0] at this
    exact List.pairwise_map.mp this
  refine List.Pairwise.filterMap _ ?_ (List.Pairwise.and_mem.mp base)
  rintro ⟨v, i⟩ ⟨w, j⟩ ⟨mi, mj, lt⟩ a ha b hb
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha hb
  obtain ⟨vi, rfl⟩ := ha
  obtain ⟨wj, rfl⟩ := hb
  rw [UInt64.lt_iff_toNat_lt, Nat.toUInt64_eq, Nat.toUInt64_eq,
    UInt64.toNat_ofNat_of_lt' (fits _ mi vi), UInt64.toNat_ofNat_of_lt' (fits _ mj wj)]
  exact lt

/-- The eligibility of a validator for an epoch is decided unless the computation overflows.

It computes one past the epoch only for a validator that is inactive and slashed.

The validator is eligible when it is active in the epoch.

It is also eligible when it is slashed and not yet withdrawable in the epoch that follows. -/
private theorem isEligibleValidator_eq_ok_iff_atFork {epoch : Epoch} {validator : Validator}
    {decided : Bool} :
    isEligibleValidator fork epoch validator = .ok decided ↔
      (isActiveValidatorAtFork fork validator epoch = true ∨ validator.slashed = false ∨
          epoch.toNat + 1 < 2 ^ 64) ∧
        decided = (isActiveValidatorAtFork fork validator epoch || (validator.slashed &&
          decide (epoch.toNat + 1 < validator.withdrawableEpoch.toNat))) := by
  unfold isEligibleValidator isActiveValidatorAtFork
  by_cases active : isActiveValidator validator epoch = true
  · simp only [active, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Bool.true_or, true_or,
      true_and]
    exact eq_comm
  by_cases slashed : validator.slashed = true
  · by_cases small : epoch.toNat + 1 < 2 ^ 64
    · have sum : epoch.toNat + (1 : UInt64).toNat < 2 ^ 64 := by simpa using small
      simp only [active, slashed, Bool.false_eq_true, ↓reduceIte, liftArith, addChecked_of_lt sum,
        liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Bool.false_or, Bool.true_and, small, or_true, true_and]
      have bound : epoch + 1 < validator.withdrawableEpoch ↔
          epoch.toNat + 1 < validator.withdrawableEpoch.toNat := by
        rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt sum, UInt64.toNat_one]
      constructor <;> rintro rfl <;> exact decide_eq_decide.mpr bound
    · simp [active, slashed, liftArith, addChecked, liftAccessor, Except.mapError, bind,
        Except.bind, small]
  · simp only [active, slashed, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq, Bool.false_or, Bool.false_and, or_true, true_or, true_and]
    exact eq_comm

/-- An active validator has an epoch below its exit epoch, so one past that epoch fits 64 bits. -/
private theorem succ_lt_of_isActiveValidator {epoch : Epoch} {validator : Validator}
    (active : isActiveValidator validator epoch = true) : epoch.toNat + 1 < 2 ^ 64 := by
  have below : epoch < validator.exitEpoch := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact active.2
  have := validator.exitEpoch.toNat_lt
  have := UInt64.lt_iff_toNat_lt.mp below
  omega

/-- The eligibility of a validator for an epoch is decided unless the computation overflows.

It computes one past the epoch only for a validator that is inactive and slashed.

The validator is eligible when it is active at its fork in the epoch.

It is also eligible when it is slashed and not yet withdrawable in the epoch that follows. -/
theorem isEligibleValidator_eq_ok_iff {epoch : Epoch} {validator : Validator} {decided : Bool} :
    isEligibleValidator fork epoch validator = .ok decided ↔
      (isActiveValidator validator epoch = true ∨ validator.slashed = false ∨
          epoch.toNat + 1 < 2 ^ 64) ∧
        decided = (isActiveValidatorAtFork fork validator epoch || (validator.slashed &&
          decide (epoch.toNat + 1 < validator.withdrawableEpoch.toNat))) := by
  rw [isEligibleValidator_eq_ok_iff_atFork]
  -- Either guard holds exactly when the slashing or the room for one more epoch does.
  --
  -- Activity at the fork implies plain activity, which leaves room for one more epoch.
  have guard : (isActiveValidatorAtFork fork validator epoch = true ∨ validator.slashed = false ∨
      epoch.toNat + 1 < 2 ^ 64) ↔ (isActiveValidator validator epoch = true ∨
      validator.slashed = false ∨ epoch.toNat + 1 < 2 ^ 64) := by
    constructor
    · rintro (active | rest)
      · exact .inl (active)
      · exact .inr rest
    · rintro (active | rest)
      · exact .inr (.inr (succ_lt_of_isActiveValidator active))
      · exact .inr rest
  rw [guard]

/-- The eligibility of a validator fails only for the epoch `2^64 - 1`.

It fails there exactly when the validator is inactive and slashed.

It then fails with an overflow. -/
private theorem isEligibleValidator_eq_error_iff_atFork {epoch : Epoch} {validator : Validator}
    {error : TransitionError} :
    isEligibleValidator fork epoch validator = .error error ↔
      isActiveValidatorAtFork fork validator epoch = false ∧ validator.slashed = true ∧
        epoch.toNat = 2 ^ 64 - 1 ∧ error = .accessor (.arith .overflow) := by
  have below := epoch.toNat_lt
  unfold isEligibleValidator isActiveValidatorAtFork
  by_cases active : isActiveValidator validator epoch = true
  · simp [active, pure, Except.pure]
  by_cases slashed : validator.slashed = true
  · by_cases small : epoch.toNat + 1 < 2 ^ 64
    · have sum : epoch.toNat + (1 : UInt64).toNat < 2 ^ 64 := by simpa using small
      simp only [active, slashed, Bool.false_eq_true, ↓reduceIte, liftArith, addChecked_of_lt sum,
        liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure, reduceCtorEq,
        false_iff, not_and]
      omega
    · have top : epoch.toNat = 2 ^ 64 - 1 := by omega
      simp [active, slashed, liftArith, addChecked, liftAccessor, Except.mapError, bind,
        Except.bind, top, eq_comm]
  · simp [active, slashed, pure, Except.pure]

/-- The eligibility of a validator fails only for the epoch `2^64 - 1`.

It fails there exactly when the validator is inactive and slashed.

It then fails with an overflow. -/
theorem isEligibleValidator_eq_error_iff {epoch : Epoch} {validator : Validator}
    {error : TransitionError} :
    isEligibleValidator fork epoch validator = .error error ↔
      isActiveValidator validator epoch = false ∧ validator.slashed = true ∧
        epoch.toNat = 2 ^ 64 - 1 ∧ error = .accessor (.arith .overflow) := by
  rw [isEligibleValidator_eq_error_iff_atFork]
  -- At the epoch `2^64 - 1` no validator is active, plainly or at its fork.
  constructor
  · rintro ⟨-, slashed, top, rfl⟩
    refine ⟨Bool.eq_false_iff.mpr fun active => ?_, slashed, top, rfl⟩
    have := succ_lt_of_isActiveValidator active
    omega
  · rintro ⟨inactive, slashed, top, rfl⟩
    refine ⟨Bool.eq_false_iff.mpr fun active => ?_, slashed, top, rfl⟩
    simp [isActiveValidatorAtFork, inactive] at active

/-- In the previous epoch of a state, the eligibility of a validator is decided without an error.

The previous epoch is at most `2^64 - 2`, so one past it does not overflow.

The validator is eligible when it is active in that epoch.

It is also eligible when it is slashed and not yet withdrawable in the epoch that follows. -/
theorem isEligibleValidator_getPreviousEpoch (validator : Validator) :
    isEligibleValidator fork (getPreviousEpoch state) validator =
      .ok (isActiveValidatorAtFork fork validator (getPreviousEpoch state) || (validator.slashed &&
        decide ((getPreviousEpoch state).toNat + 1 < validator.withdrawableEpoch.toNat))) := by
  have previous := getPreviousEpoch_toNat state
  have below := (getCurrentEpoch state).toNat_lt
  exact isEligibleValidator_eq_ok_iff.mpr ⟨.inr (.inr (by omega)), rfl⟩

/-- At a position of the registry, eligibility is one of two cases.

It is attesting in the previous epoch.

Or it is a slashing not yet withdrawable in the epoch that follows. -/
theorem eligibleAtPosition_eq {index : ValidatorIndex} {validator : Validator}
    (found : state.validators.data[index.toNat]? = some validator) :
    eligibleAtPosition state validator index.toNat =
      (isAttestingAtFork state index validator (getPreviousEpoch state) || (validator.slashed &&
        decide ((getPreviousEpoch state).toNat + 1 < validator.withdrawableEpoch.toNat))) := by
  by_cases pq : Fork.pq ≤ fork
  · have inside : index.toNat < state.validators.data.size :=
      (Array.getElem?_eq_some_iff.mp found).1
    -- The mark at the position is set exactly when the index is among the attesting ones.
    have marked : (markIndices state.validators.data.size
        (getActiveValidatorIndices state (getPreviousEpoch state))).getD index.toNat false =
        (getActiveValidatorIndices state (getPreviousEpoch state)).contains index := by
      rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
      simp only [inside, ↓reduceIte, Option.getD_some]
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem, List.any_eq_true]
      constructor
      · rintro ⟨other, member, same⟩
        rwa [UInt64.toNat_inj.mp (beq_iff_eq.mp same)] at member
      · exact fun member => ⟨index, member, beq_self_eq_true _⟩
    simp only [eligibleAtPosition, pq, ↓reduceIte, marked, isAttestingAtFork, ↓reduceDIte]
  · rw [eligibleAtPosition_of_lt (Nat.lt_of_not_le pq), isEligibleValidator_getPreviousEpoch,
      isAttestingAtFork_of_lt (Nat.lt_of_not_le pq)]
    rfl

/-- With `AttestingSetsActive`, a validator eligible at its position is in one of two cases.

It is active in the previous epoch, or slashed and not yet withdrawable in the epoch that follows.

From PQ `AttestingSetsActive` makes each attesting-set member active at its epoch.

So this holds at every fork. -/
theorem eligibleAtPosition_active_or_slashed (activeSets : AttestingSetsActive state)
    {validator : Validator} {position : Nat}
    (found : state.validators.data[position]? = some validator)
    (eligible : eligibleAtPosition state validator position = true) :
    isActiveValidator validator (getPreviousEpoch state) = true ∨
      validator.slashed = true ∧
        (getPreviousEpoch state).toNat + 1 < validator.withdrawableEpoch.toNat := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [eligibleAtPosition, pq, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at eligible
    rcases eligible with marked | slashed
    · -- The mark names an index that attests, and its record reads this validator.
      have inside : position < state.validators.data.size :=
        (Array.getElem?_eq_some_iff.mp found).1
      rw [Array.getD_eq_getD_getElem?, getElem?_markIndices] at marked
      simp only [inside, ↓reduceIte, Option.getD_some, List.any_eq_true, beq_iff_eq] at marked
      obtain ⟨index, member, same⟩ := marked
      obtain ⟨attestingSet, read, listed⟩ := (mem_getActiveValidatorIndices_pq pq).mp member
      exact .inl (activeSets pq _ attestingSet read index listed validator (same ▸ found))
    · exact .inr slashed
  · have eligible' := eligible
    rw [eligibleAtPosition_of_lt (Nat.lt_of_not_le pq), isEligibleValidator_getPreviousEpoch]
      at eligible'
    simpa [isActiveValidatorAtFork] using eligible'

/-- Take the eligible indices of a state, computed without an error.

A position is among them exactly when it holds an eligible validator.

The validator is eligible when it attests in the previous epoch.

Before PQ it attests when it is active.

From PQ it attests when it is a member of the epoch's attesting set.

It is also eligible when it is slashed and not yet withdrawable in the epoch that follows. -/
theorem mem_getEligibleValidatorIndices_iff {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) {index : ValidatorIndex} :
    index ∈ eligible ↔ ∃ validator, state.validators.data[index.toNat]? = some validator ∧
      (isAttestingAtFork state index validator (getPreviousEpoch state) = true ∨
        validator.slashed = true ∧
          (getPreviousEpoch state).toNat + 1 < validator.withdrawableEpoch.toNat) := by
  have fits := getEligibleValidatorIndices_fits computed
  rw [getEligibleValidatorIndices_eq computed, List.mem_filterMap]
  constructor
  · rintro ⟨⟨validator, position⟩, member, image⟩
    obtain ⟨passes, picked⟩ := Option.ite_none_right_eq_some.mp image
    have small := fits _ member passes
    obtain rfl := Option.some.inj picked
    rw [List.mem_zipIdx_iff_getElem?] at member
    have same : position.toUInt64.toNat = position := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
    have found : state.validators.data[position.toUInt64.toNat]? = some validator := by
      rw [same]; simpa using member
    refine ⟨validator, found, ?_⟩
    have passes' := passes
    rw [← same, eligibleAtPosition_eq found] at passes'
    simpa using passes'
  · rintro ⟨validator, found, passes⟩
    refine ⟨(validator, index.toNat), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simpa using found
    · dsimp only
      rw [eligibleAtPosition_eq found]
      rcases passes with active | ⟨slashed, late⟩
      · simp [active]
      · simp [slashed, late]

/-- Each validator that attests in the previous epoch is eligible for the rewards of that epoch:
before PQ when it is active, from PQ when its record attests. -/
theorem mem_getEligibleValidatorIndices_of_attesting {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) {index : ValidatorIndex}
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    (attesting : isAttestingAtFork state index validator (getPreviousEpoch state) = true) :
    index ∈ eligible :=
  (mem_getEligibleValidatorIndices_iff computed).mpr ⟨validator, found, .inl attesting⟩

/-- From Altair, a validator that set a flag earns nothing for it in a leak, else its share. -/
theorem getFlagIndexDeltas_reward
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- Each position of the registry fits 64 bits.
    (indexable : state.RegistryIndexable)
    -- The deltas of the flag are `rewards` and `penalties`.
    (computed : getFlagIndexDeltas config state altair flagIndex = .ok { rewards, penalties })
    {participating : List ValidatorIndex}
    -- The active unslashed validators that set the flag in the previous epoch are `participating`.
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    {participatingBalance total : Gwei}
    -- The total balance of `participating` is `participatingBalance`.
    (weighed : getTotalBalance state participating = .ok participatingBalance)
    -- The balance that scales the flag rewards is `total`.
    --
    -- Before PQ it is the total active balance, and from PQ it reads the previous epoch's set.
    (active : flagRewardBalance state = .ok total)
    -- The validator `index` is one of `participating`.
    {index : ValidatorIndex} (present : index ∈ participating) :
    -- For the base reward total `baseTotal`, the base reward of `index` is some `base`.
    --
    -- From PQ the base reward total is the total active stake.
    ∃ baseTotal base leak, getBaseRewardTotal config state = .ok baseTotal ∧
      getBaseReward state baseTotal index = .ok base ∧
      -- The leak check of the state gives some `leak`.
      isInInactivityLeak state = .ok leak ∧
      -- The reward at `index` is zero in a leak.
      (rewards.getD index.toNat 0).toNat = if leak then 0 else
        -- Otherwise it is the flag's weight in `base`, scaled by the share that set the flag.
        base.toNat * (participationFlagWeight fork flagIndex).toNat *
          -- The share is the balance that set the flag over the active one, in whole increments.
          (participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) := by
  obtain ⟨_, balance, sum, eligible, found, balanced, summed, bt, btOk, -, listed, folded⟩ :=
    getFlagIndexDeltas_ok_iff.mp
    computed
  obtain rfl := Except.ok.inj (flagged.symm.trans found)
  obtain rfl : balance = participatingBalance := Except.ok.inj (balanced.symm.trans weighed)
  obtain rfl : sum = total := Except.ok.inj (summed.symm.trans active)
  -- The validator is active in the previous epoch, so the fold reaches it once.
  obtain ⟨activeBefore, -, -⟩ := mem_getUnslashedParticipatingIndices flagged index present
  -- The participant's balance was summed, so it names a validator of the registry.
  have named := (getTotalBalance_ok_iff.mp weighed).1 index present
  obtain ⟨validator, read, isActive⟩ :
      ∃ validator, state.validators.data[index.toNat]? = some validator ∧
        isAttestingAtFork state index validator (getPreviousEpoch state) = true := by
    by_cases pq : Fork.pq ≤ fork
    · exact ⟨_, Array.getElem?_eq_getElem named,
        by simpa [isAttestingAtFork, pq] using activeBefore⟩
    · exact (mem_getActiveValidatorIndices_of_indexable indexable
        (.of_lt (Nat.lt_of_not_le pq) state)).mp activeBefore
  have inside : index.toNat < state.validators.data.size := (Array.getElem?_eq_some_iff.mp read).1
  have sorted := getEligibleValidatorIndices_sorted listed
  obtain ⟨first, last, rfl⟩ :=
    List.append_of_mem (mem_getEligibleValidatorIndices_of_attesting listed read
      isActive)
  rw [List.pairwise_append, List.pairwise_cons] at sorted
  have notFirst : index ∉ first :=
    fun mem => UInt64.lt_irrefl _ (sorted.2.2 index mem index List.mem_cons_self)
  have notLast : index ∉ last := fun mem => UInt64.lt_irrefl _ (sorted.2.1.1 index mem)
  have set : (markIndices state.validators.data.size participating).getD index.toNat false =
      true := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    simpa [inside] using ⟨index, present, rfl⟩
  rw [List.foldlM_append, bind_ok_iff] at folded
  obtain ⟨middle, before, folded⟩ := folded
  rw [List.foldlM_cons, bind_ok_iff] at folded
  obtain ⟨step, stepped, after⟩ := folded
  have zero := foldlM_addFlagDelta_reward_of_not_mem notFirst before
  have kept := foldlM_addFlagDelta_reward_of_not_mem notLast after
  simp only at zero kept
  -- The step reads the base reward of the validator and the leak.
  obtain ⟨base, based⟩ := addFlagDelta_base stepped
  obtain ⟨leak, leaking⟩ := addFlagDelta_leak stepped set
  refine ⟨bt, base, leak, btOk, based, leaking, ?_⟩
  rw [kept, addFlagDelta_reward_of_set stepped set based leaking, zero, replicate_getD_zero,
    UInt64.toNat_zero, Nat.zero_add, UInt64.toNat_div, UInt64.toNat_div]

/-- The inactivity deltas hold no reward, at every fork. -/
theorem getInactivityPenaltyDeltas_rewards {config : Config} {rewards penalties : Array Gwei}
    (computed : getInactivityPenaltyDeltas config state = .ok { rewards, penalties }) (j : Nat) :
    rewards.getD j 0 = 0 := by
  unfold getInactivityPenaltyDeltas at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := computed
    exact replicate_getD_zero _ _
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := computed
      exact replicate_getD_zero _ _
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨rfl, _⟩ := computed
      exact replicate_getD_zero _ _

/-- One step of the inactivity penalties keeps the penalty of a validator with a timely target. -/
theorem addInactivityScorePenalty_matched {config : Config} {altair : .altair ≤ fork}
    {targetMatched : Array Bool} {penalties next : Array Gwei} {index : ValidatorIndex}
    (computed : addInactivityScorePenalty config state altair targetMatched penalties index =
      .ok next)
    {j : Nat} (matched : targetMatched.getD j false = true) :
    next.getD j 0 = penalties.getD j 0 := by
  unfold addInactivityScorePenalty at computed
  split at computed
  · cases computed
    rfl
  · rename_i unmatched
    simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff] at computed
      obtain ⟨_, _, _, _, _, _, ok⟩ := computed
      exact addDelta_getD_of_ne ok fun same => unmatched (same ▸ matched)
    · cases computed

/-- From Altair, a validator with a timely previous target pays no inactivity penalty. -/
theorem getInactivityPenaltyDeltas_target {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    {rewards penalties : Array Gwei}
    -- The inactivity deltas are `rewards` and `penalties`, in a leak or outside one.
    (computed : getInactivityPenaltyDeltas config state = .ok { rewards, penalties })
    {matching : List ValidatorIndex}
    -- The unslashed validators with a timely target in the previous epoch are `matching`.
    (timely : getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
      (getPreviousEpoch state) = .ok matching)
    -- The validator `index` is one of them.
    {index : ValidatorIndex} (present : index ∈ matching)
    -- It is a position of the registry.
    (inside : index.toNat < state.validators.data.size) :
    -- The penalty at `index` is zero.
    penalties.getD index.toNat 0 = 0 := by
  unfold getInactivityPenaltyDeltas at computed
  dsimp only at computed
  simp only [altair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, timely, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, found, _, _, _, folded, _, rfl⟩ := computed
  cases found
  have set : (markIndices state.validators.data.size matching).getD index.toNat false = true := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    simpa [inside] using ⟨index, present, rfl⟩
  exact foldlM_ok_invariant (fun deltas : Array Gwei => deltas.getD index.toNat 0 = 0)
    (fun _ _ _ before step => (addInactivityScorePenalty_matched step set).trans before)
    (replicate_getD_zero _ _) folded

/-- In the first epoch, rewards and penalties change nothing. -/
theorem processRewardsAndPenalties_genesis (config : Config)
    (genesis : getCurrentEpoch state = GENESIS_EPOCH) :
    processRewardsAndPenalties config state = .ok state := by
  simp [processRewardsAndPenalties, genesis, pure, Except.pure]

/-- Applying the deltas of one validator keeps the sizes. -/
theorem sameSizes_applyDeltas {rewards penalties : Array Gwei} {index : Nat}
    (computed : applyDeltas rewards penalties state index = .ok after) : SameSizes state after := by
  simp only [applyDeltas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, raised, raisedOk, _, _, lowered⟩ := computed
  exact (sameSizes_increaseBalance raisedOk).trans (sameSizes_decreaseBalance lowered)

/-- Applying some deltas to every validator keeps the sizes. -/
theorem sameSizes_applyAllDeltas {deltas : RewardsAndPenalties}
    (computed : applyAllDeltas state deltas = .ok after) : SameSizes state after :=
  foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans (fun _ _ _ ok => sameSizes_applyDeltas ok)
    computed

/-- From Altair, the rewards step after genesis.

It applies the flag deltas, scaled for the orbit from PQ, then the inactivity deltas, in turn. -/
theorem processRewardsAndPenalties_altair_steps {config : Config} (altair : .altair ≤ fork)
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    (computed : processRewardsAndPenalties config state = .ok after) :
    ∃ raw flagDeltas inactivityDeltas,
      (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
        (getFlagIndexDeltas config state altair) = .ok raw ∧
      (∀ pq : .pq ≤ fork, raw.mapM (scaleOrbitDeltas state pq) = .ok flagDeltas) ∧
      (¬.pq ≤ fork → flagDeltas = raw) ∧
      getInactivityPenaltyDeltas config state = .ok inactivityDeltas ∧
      (flagDeltas ++ [inactivityDeltas]).foldlM applyAllDeltas state = .ok after := by
  simp only [processRewardsAndPenalties, later, altair, ↓reduceIte, ↓reduceDIte] at computed
  obtain ⟨raw, flagged, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · rename_i pq
    obtain ⟨flagDeltas, scaled, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨inactivityDeltas, penalized, applied⟩ := bind_ok_iff.mp computed
    exact ⟨raw, flagDeltas, inactivityDeltas, flagged, fun _ => scaled,
      fun notPq => absurd pq notPq, penalized, applied⟩
  · rename_i notPq
    obtain ⟨flagDeltas, scaled, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨inactivityDeltas, penalized, applied⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq] at scaled
    exact ⟨raw, flagDeltas, inactivityDeltas, flagged, fun pq => absurd pq notPq,
      fun _ => scaled.symm, penalized, applied⟩

/-- Rewards and penalties keep the sizes, at every fork. -/
theorem processRewardsAndPenalties_sameSizes {config : Config}
    (computed : processRewardsAndPenalties config state = .ok after) : SameSizes state after := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · simp only [processRewardsAndPenalties, genesis, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at computed
    exact computed ▸ SameSizes.refl _
  by_cases altair : Fork.altair ≤ fork
  · obtain ⟨_, _, _, -, -, -, -, applied⟩ :=
      processRewardsAndPenalties_altair_steps altair genesis computed
    exact foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => sameSizes_applyAllDeltas ok) applied
  · simp only [processRewardsAndPenalties, genesis, altair, ↓reduceIte, ↓reduceDIte,
      bind_ok_iff] at computed
    obtain ⟨_, _, applied⟩ := computed
    exact sameSizes_applyAllDeltas applied

/-! ## Finality delay and the inactivity leak -/

/-- The finality delay exists exactly when the finalized epoch is not after the previous epoch.

It is then the difference of the two. -/
theorem getFinalityDelay_ok_iff {delay : Epoch} :
    getFinalityDelay state = .ok delay ↔
      state.finalizedCheckpoint.epoch.toNat ≤ (getPreviousEpoch state).toNat ∧
        delay.toNat = (getPreviousEpoch state).toNat - state.finalizedCheckpoint.epoch.toNat := by
  unfold getFinalityDelay
  rw [liftAccessor_ok, liftArith, mapError_ok_iff, subChecked_ok_iff]

/-- The chain leaks exactly when its finality delay exists and exceeds the fixed number of epochs.

The answer says whether it does. -/
theorem isInInactivityLeak_ok_iff {leak : Bool} :
    isInInactivityLeak state = .ok leak ↔
      ∃ delay, getFinalityDelay state = .ok delay ∧
        (leak = true ↔ preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay) := by
  unfold isInInactivityLeak
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨delay, found, rfl⟩
    exact ⟨delay, found, by simp⟩
  · rintro ⟨delay, found, iff⟩
    refine ⟨delay, found, ?_⟩
    cases leak <;> simp_all

/-! ## The earliest inclusion of each signer -/

/-- A vote replaces the previous one exactly when its inclusion delay is strictly smaller.

With no previous vote, the new vote is always kept. -/
theorem keepEarliest_eq_some_iff {vote chosen : PendingAttestation preset}
    {previous : Option (PendingAttestation preset)} :
    keepEarliest vote previous = some chosen ↔
      (previous = some chosen ∧ chosen.inclusionDelay ≤ vote.inclusionDelay) ∨
        (vote = chosen ∧
          ∀ old, previous = some old → vote.inclusionDelay < old.inclusionDelay) := by
  cases previous with
  | none => simp [keepEarliest]
  | some old =>
    simp only [keepEarliest, Option.some.injEq, forall_eq']
    by_cases earlier : vote.inclusionDelay < old.inclusionDelay
    · simp only [earlier, ↓reduceIte, Option.some.injEq, and_true, iff_or_self, and_imp]
      rintro rfl later
      exact absurd later (UInt64.not_le.mpr earlier)
    · simp only [earlier, ↓reduceIte, Option.some.injEq, and_false, or_false, iff_self_and]
      rintro rfl
      exact UInt64.not_lt.mp earlier

/-- A signer has a given registry position exactly when its index is that position. -/
theorem signerPosition?_eq_some_iff {size : Nat} {index : ValidatorIndex} {i : Fin size} :
    signerPosition? size index = some i ↔ index.toNat = i.val := by
  unfold signerPosition?
  split
  · simp [Fin.ext_iff]
  · have := i.isLt
    simp only [reduceCtorEq, false_iff]
    omega

/-- The pass updates, in order, the registry position of each signer of each vote. -/
theorem earliestInclusions_eq_foldl (size : Nat)
    (signed : Array (PendingAttestation preset × List ValidatorIndex)) :
    earliestInclusions size signed =
      (signed.toList.foldl (init := Vector.replicate size none) fun best (attestation, signers) =>
        (signers.filterMap (signerPosition? size)).foldl (init := best) fun best i =>
          best.set i.val (keepEarliest attestation best[i.val])).toArray := by
  unfold earliestInclusions
  rw [← Array.foldl_toList]
  simp only [List.foldl_filterMap]
  congr 2
  funext best pair
  congr 1
  funext best index
  cases signerPosition? size index <;> rfl

/-- The earliest inclusions have one entry for each validator.

An entry that holds an attestation holds the attestation of one of the signed pairs. -/
theorem earliestInclusions_size_and_mem {size : Nat}
    {signed : Array (PendingAttestation preset × List ValidatorIndex)} :
    (earliestInclusions size signed).size = size ∧
      ∀ (i : Nat) (a : PendingAttestation preset),
        (earliestInclusions size signed)[i]? = some (some a) →
          ∃ signers, (a, signers) ∈ signed.toList := by
  let Inv (best : Vector (Option (PendingAttestation preset)) size) : Prop :=
    ∀ (i : Nat) (a : PendingAttestation preset), best[i]? = some (some a) →
      ∃ signers, (a, signers) ∈ signed.toList
  rw [earliestInclusions_eq_foldl]
  refine ⟨Vector.size_toArray _, ?_⟩
  simp only [Vector.getElem?_toArray]
  -- The start holds no attestation.
  refine List.foldlRecOn (motive := Inv) _ _ (fun i a found => ?_) ?_
  · rw [Vector.getElem?_replicate] at found
    split at found <;> cases found
  rintro best kept ⟨attestation, signers⟩ pair
  refine List.foldlRecOn (motive := Inv) _ _ kept ?_
  intro best kept index _ j a found
  -- Only the signer can gain an entry, and only for this vote.
  rw [Vector.getElem?_set] at found
  split at found
  · rename_i same
    subst same
    simp only [Option.some.injEq] at found
    rcases keepEarliest_eq_some_iff.mp found with ⟨entry, _⟩ | ⟨rfl, _⟩
    · exact kept _ _ (by rw [Vector.getElem?_eq_getElem index.isLt, entry])
    · exact ⟨signers, pair⟩
  · exact kept j a found

/-! ## Balances after the rewards and penalties -/

/-- The deltas apply exactly at a valid position with both entries and no overflow. -/
theorem applyDeltas_eq_ok_iff {rewards penalties : Array Gwei} {position : Nat} :
    -- The deltas at `position` give `after` exactly when the facts below hold.
    applyDeltas rewards penalties state position = .ok after ↔
      -- The position is below `2^64`.
      position < 2 ^ 64 ∧
      -- The rewards and the penalties each have an entry at the position.
      position < rewards.size ∧ position < penalties.size ∧
      -- The position names a balance of the state.
      ∃ inside : position < state.balances.data.size,
        -- That balance plus the reward stays below `2^64`.
        state.balances.data[position].toNat + (rewards.getD position 0).toNat < 2 ^ 64 ∧
          -- The new balance is the old one plus the reward, minus the penalty, stopping at zero.
          after = state.putBalance position inside
            (saturatingSub (state.balances.data[position] + rewards.getD position 0)
              (penalties.getD position 0)) := by
  simp only [applyDeltas, liftAccessor_ok, bind_ok_iff, increaseBalance_eq_ok_iff,
    decreaseBalance_eq_ok_iff, exists_rewardEntry (0 : Gwei)]
  constructor
  · rintro ⟨converted, convertedOk, reward, _, ⟨inside, fits, rfl⟩, penalty, again, rfl⟩
    obtain ⟨small, same⟩ := ofNatChecked_ok_iff.mp (mapError_ok_iff.mp convertedOk)
    subst same
    exact ⟨small, reward, penalty, inside, fits, by simp [BeaconState.putBalance]⟩
  · rintro ⟨small, reward, penalty, inside, fits, rfl⟩
    -- Below `2^64` the position is its own validator position.
    have same : position.toUInt64.toNat = position := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
    have inside' : position.toUInt64.toNat < state.balances.data.size := by rw [same]; exact inside
    refine ⟨position.toUInt64, by rw [liftArith, ofNatChecked_of_lt small]; rfl, reward, _,
      ⟨inside', by simpa [same] using fits, rfl⟩, penalty,
      by simpa [BeaconState.putBalance] using inside',
      by simp [BeaconState.putBalance, same]⟩

/-- Applying the deltas of one validator changes only the balances. -/
theorem applyDeltas_frame {rewards penalties : Array Gwei} {index : Nat}
    (computed : applyDeltas rewards penalties state index = .ok after) :
    after = { state with balances := after.balances } := by
  obtain ⟨_, _, _, _, _, rfl⟩ := applyDeltas_eq_ok_iff.mp computed
  rfl

/-- Applying some deltas to every validator changes only the balances. -/
theorem applyAllDeltas_frame {deltas : RewardsAndPenalties}
    (computed : applyAllDeltas state deltas = .ok after) :
    after = { state with balances := after.balances } :=
  foldlM_ok_rel (fun a b : BeaconState preset fork => b = { a with balances := b.balances })
    (fun _ => rfl) (fun one two => by rw [two, one]) (fun _ _ _ ok => applyDeltas_frame ok) computed

/-- Rewards and penalties change only the balances, at every fork. -/
theorem processRewardsAndPenalties_frame {config : Config}
    (computed : processRewardsAndPenalties config state = .ok after) :
    after = { state with balances := after.balances } := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · simp only [processRewardsAndPenalties, genesis, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at computed
    subst computed
    rfl
  by_cases altair : Fork.altair ≤ fork
  · obtain ⟨_, _, _, -, -, -, -, applied⟩ :=
      processRewardsAndPenalties_altair_steps altair genesis computed
    exact foldlM_ok_rel (fun a b : BeaconState preset fork => b = { a with balances := b.balances })
      (fun _ => rfl) (fun one two => by rw [two, one]) (fun _ _ _ ok => applyAllDeltas_frame ok)
      applied
  · simp only [processRewardsAndPenalties, genesis, altair, ↓reduceIte, ↓reduceDIte,
      bind_ok_iff] at computed
    obtain ⟨_, _, applied⟩ := computed
    exact applyAllDeltas_frame applied

/-- A fold over the first positions whose step acts on the balance at its own position. -/
theorem foldlM_range_balances {ε : Type}
    {step : BeaconState preset fork → Nat → Except ε (BeaconState preset fork)}
    (Keep : BeaconState preset fork → Prop) (Relates : Nat → Option Gwei → Option Gwei → Prop)
    {count : Nat}
    -- Each step below `count` from a state with the kept property gives a state with it.
    (stepped : ∀ {last next : BeaconState preset fork} {j : Nat}, j < count → Keep last →
      step last j = .ok next → Keep next ∧
        -- Such a step relates the old and new entries at its position.
        Relates j last.balances.data[j]? next.balances.data[j]? ∧
        -- Such a step keeps the entries at the other positions.
        ∀ k, k ≠ j → next.balances.data[k]? = last.balances.data[k]?)
    -- The start state has the kept property.
    (kept : Keep state)
    -- The fold over the positions below `count` gives `after`.
    (computed : (List.range count).foldlM step state = .ok after) :
    -- The state `after` has the kept property.
    Keep after ∧
      -- At each position below `count`, the old and new entries are related.
      ∀ i, (i < count → Relates i state.balances.data[i]? after.balances.data[i]?) ∧
      -- At each position from `count` on, the entry is kept.
      (count ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  induction count generalizing after with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨kept, fun _ => ⟨fun lt => absurd lt (Nat.not_lt_zero _), fun _ => rfl⟩⟩
  | succ count ih =>
    rw [List.range_succ, List.foldlM_append, bind_ok_iff] at computed
    obtain ⟨middle, folded, last⟩ := computed
    simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at last
    obtain ⟨final, step, rfl⟩ := last
    obtain ⟨keptMiddle, low⟩ := ih (fun lt => stepped (Nat.lt_succ_of_lt lt)) folded
    obtain ⟨keptFinal, atCount, other⟩ := stepped (Nat.lt_succ_self count) keptMiddle step
    rw [(low count).2 (Nat.le_refl _)] at atCount
    refine ⟨keptFinal, fun i => ⟨fun lt => ?_, fun ge => ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · rw [other i (by omega)]
        exact (low i).1 lt
      · exact atCount
    · rw [other i (by omega)]
      exact (low i).2 (by omega)

/-- The deltas of the first positions each apply at their own position.

The other balances stay. -/
private theorem foldlM_applyDeltas_balances {rewards penalties : Array Gwei} {count : Nat}
    (computed : (List.range count).foldlM (applyDeltas rewards penalties) state = .ok after) :
    ∀ i, (i < count → ∃ balance, state.balances.data[i]? = some balance ∧
      balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64 ∧
      after.balances.data[i]? =
        some (saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0))) ∧
    (count ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  refine (foldlM_range_balances (fun _ => True) (fun i old new => ∃ balance, old = some balance ∧
    balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64 ∧
    new = some (saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0)))
    (fun {middle final j} lt _ step => ?_) trivial computed).2
  obtain ⟨_, _, _, inside, fits, rfl⟩ := applyDeltas_eq_ok_iff.mp step
  refine ⟨trivial, ⟨middle.balances.data[j], Array.getElem?_eq_getElem inside, fits, ?_⟩,
    fun k ne => ?_⟩
  · simp [BeaconState.putBalance, inside]
  · simp [BeaconState.putBalance, Ne.symm ne]

/-- Applying some deltas changes the balance of each validator. -/
theorem applyAllDeltas_balances {rewards penalties : Array Gwei}
    -- Applying the deltas gives `after`, so no reward or penalty of a validator is missing.
    (computed : applyAllDeltas state { rewards, penalties } = .ok after) (i : Nat) :
    -- A validator `i` of the registry has some old balance `balance`.
    (i < state.validators.data.size → ∃ balance, state.balances.data[i]? = some balance ∧
      -- Adding the reward to that balance stays below `2^64`.
      balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64 ∧
      -- The new balance is the old one plus the reward, minus the penalty, stopping at zero.
      after.balances.data[i]? =
        some (saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0))) ∧
    -- The balances past the registry stay.
    (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) :=
  foldlM_applyDeltas_balances computed i

/-- A list of deltas that applies acts on each balance in the order of the list. -/
theorem foldlM_applyAllDeltas_balances {deltas : List RewardsAndPenalties}
    -- Applying each set of deltas of the list in turn gives `after`.
    (computed : deltas.foldlM applyAllDeltas state = .ok after) (i : Nat) :
    -- Each set of deltas adds the reward at `i`, then subtracts the penalty, stopping at zero.
    (i < state.validators.data.size → after.balances.data[i]? =
      state.balances.data[i]?.map fun balance => deltas.foldl (fun balance delta =>
        saturatingSub (balance + delta.rewards.getD i 0) (delta.penalties.getD i 0)) balance) ∧
    -- At `i`, the fold with checked additions succeeds and ends at that same balance.
    (i < state.validators.data.size → ∀ balance, state.balances.data[i]? = some balance →
      deltas.foldlM (fun balance delta => (addChecked balance (delta.rewards.getD i 0)).map
          fun raised => saturatingSub raised (delta.penalties.getD i 0)) balance =
        .ok (deltas.foldl (fun balance delta =>
          saturatingSub (balance + delta.rewards.getD i 0) (delta.penalties.getD i 0)) balance)) ∧
    -- The balances past the registry stay.
    (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  induction deltas generalizing state with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨fun _ => by cases state.balances.data[i]? <;> rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | cons delta deltas ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, applied, folded⟩ := computed
    -- The first deltas keep the registry, so the rest apply to a registry of the same size.
    have sizes := sameSizes_applyAllDeltas applied
    have later := ih (state := middle) folded
    rw [sizes.1] at later
    have first := applyAllDeltas_balances (rewards := delta.rewards)
      (penalties := delta.penalties) applied i
    refine ⟨fun lt => ?_, fun lt balance held => ?_, fun ge => (later.2.2 ge).trans (first.2 ge)⟩
    · obtain ⟨balance, found, -, raised⟩ := first.1 lt
      rw [later.1 lt, raised, found]
      rfl
    · obtain ⟨balance', found, fits, raised⟩ := first.1 lt
      obtain rfl : balance' = balance := Option.some.inj (found.symm.trans held)
      -- The first reward fits, so the checked addition gives the wrapping sum.
      rw [List.foldlM_cons, addChecked_of_lt fits]
      exact later.2.1 lt _ raised

/-- Before Altair and after the first epoch, rewards and penalties apply the attestation deltas. -/
theorem processRewardsAndPenalties_balances_of_lt_altair {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The current epoch is not the genesis epoch.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after) :
    -- The attestation deltas of the state are some `rewards` and `penalties`.
    ∃ rewards penalties, getAttestationDeltas config state before = .ok { rewards, penalties } ∧
      -- A validator `i` of the registry has some old balance `balance`.
      ∀ i, (i < state.validators.data.size → ∃ balance, state.balances.data[i]? = some balance ∧
        -- Adding the reward to that balance stays below `2^64`.
        balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64 ∧
        -- The new balance is the old one plus the reward, minus the penalty, stopping at zero.
        after.balances.data[i]? =
          some (saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0))) ∧
      -- The balances past the registry stay.
      (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  simp only [processRewardsAndPenalties, later, notAltair, ↓reduceIte, ↓reduceDIte,
    bind_ok_iff] at computed
  obtain ⟨⟨rewards, penalties⟩, found, applied⟩ := computed
  exact ⟨rewards, penalties, found, applyAllDeltas_balances applied⟩

/-- From Altair and after the first epoch, the step applies flag deltas, then inactivity deltas. -/
theorem processRewardsAndPenalties_balances_of_altair {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The current epoch is not the genesis epoch.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after) :
    -- There are deltas `flagDeltas` of the flags and `inactivityDeltas` of inactivity.
    ∃ raw flagDeltas inactivityDeltas,
      -- The deltas of each flag, in the order of the flags, are `flagDeltas`.
      (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
        (getFlagIndexDeltas config state altair) = .ok raw ∧
      -- From PQ the applied flag deltas are the raw ones scaled for the orbit; before, the raw.
      (∀ pq : .pq ≤ fork, raw.mapM (scaleOrbitDeltas state pq) = .ok flagDeltas) ∧
      (¬.pq ≤ fork → flagDeltas = raw) ∧
      -- The inactivity deltas are `inactivityDeltas`.
      getInactivityPenaltyDeltas config state = .ok inactivityDeltas ∧
      -- Each set of deltas adds the reward at `i`, then subtracts the penalty, stopping at zero.
      ∀ i, (i < state.validators.data.size → after.balances.data[i]? =
        state.balances.data[i]?.map fun balance =>
          (flagDeltas ++ [inactivityDeltas]).foldl (fun balance delta =>
            saturatingSub (balance + delta.rewards.getD i 0) (delta.penalties.getD i 0)) balance) ∧
      -- At `i`, the fold with checked additions succeeds and ends at that same balance.
      (i < state.validators.data.size → ∀ balance, state.balances.data[i]? = some balance →
        (flagDeltas ++ [inactivityDeltas]).foldlM (fun balance delta =>
            (addChecked balance (delta.rewards.getD i 0)).map
              fun raised => saturatingSub raised (delta.penalties.getD i 0)) balance =
          .ok ((flagDeltas ++ [inactivityDeltas]).foldl (fun balance delta =>
            saturatingSub (balance + delta.rewards.getD i 0) (delta.penalties.getD i 0)) balance)) ∧
      -- The balances past the registry stay.
      (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  obtain ⟨raw, flagDeltas, inactivityDeltas, flagged, scaled, unscaled, penalized, applied⟩ :=
    processRewardsAndPenalties_altair_steps altair later computed
  exact ⟨raw, flagDeltas, inactivityDeltas, flagged, scaled, unscaled, penalized,
    foldlM_applyAllDeltas_balances applied⟩

/-! ## Unpaid penalties across a sequence of deltas -/

/-- Add a reward and apply a saturating penalty to a natural balance. -/
def applyRewardPenaltyNat (balance : Nat) (delta : Nat × Nat) : Nat :=
  balance + delta.1 - delta.2

/-- Sum the penalties left unpaid as each delta adds its reward, then subtracts its penalty.

At each step that is the amount by which the penalty exceeds the balance plus the reward. -/
def unpaidPenalty : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | balance, delta :: rest =>
    (delta.2 - (balance + delta.1)) + unpaidPenalty (applyRewardPenaltyNat balance delta) rest

/-- The run ends at the start balance plus the rewards and the unpaid total, minus the penalties. -/
theorem unpaidPenalty_balance (balance : Nat) (deltas : List (Nat × Nat)) :
    deltas.foldl applyRewardPenaltyNat balance + (deltas.map Prod.snd).sum =
      balance + (deltas.map Prod.fst).sum + unpaidPenalty balance deltas := by
  induction deltas generalizing balance with
  | nil => simp [unpaidPenalty]
  | cons delta rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, unpaidPenalty]
    have tail := ih (balance := applyRewardPenaltyNat balance delta)
    unfold applyRewardPenaltyNat at *
    omega

private theorem unpaidPenalty_take_le (balance : Nat) (deltas : List (Nat × Nat)) (k : Nat) :
    unpaidPenalty balance (deltas.take k) ≤ unpaidPenalty balance deltas := by
  induction deltas generalizing balance k with
  | nil => simp [unpaidPenalty]
  | cons delta rest ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only [List.take_succ_cons, unpaidPenalty]
      exact Nat.add_le_add_left (ih (balance := applyRewardPenaltyNat balance delta) (k := k)) _

/-- No penalty goes unpaid when the start balance covers all of them. -/
theorem unpaidPenalty_eq_zero_of_sum_le {balance : Nat} {deltas : List (Nat × Nat)}
    (covered : (deltas.map Prod.snd).sum ≤ balance) : unpaidPenalty balance deltas = 0 := by
  induction deltas generalizing balance with
  | nil => rfl
  | cons delta rest ih =>
    simp only [List.map_cons, List.sum_cons] at covered
    simp only [unpaidPenalty, applyRewardPenaltyNat]
    rw [ih (by omega)]
    omega

/-- The unpaid total is the largest shortfall of a prefix of the deltas.

That shortfall is the amount by which the prefix's penalties exceed the balance plus its rewards. -/
theorem unpaidPenalty_eq_max_prefix (balance : Nat) (deltas : List (Nat × Nat)) :
    -- Every prefix falls short by at most the unpaid total.
    (∀ k, ((deltas.take k).map Prod.snd).sum -
        (balance + ((deltas.take k).map Prod.fst).sum) ≤ unpaidPenalty balance deltas) ∧
    -- Some prefix falls short by exactly the unpaid total.
    ∃ k ≤ deltas.length, unpaidPenalty balance deltas =
      ((deltas.take k).map Prod.snd).sum - (balance + ((deltas.take k).map Prod.fst).sum) := by
  refine ⟨fun k => ?_, ?_⟩
  · have balanceOfPrefix := unpaidPenalty_balance balance (deltas.take k)
    have bound := unpaidPenalty_take_le balance deltas k
    omega
  · induction deltas generalizing balance with
    | nil => exact ⟨0, Nat.le_refl _, by simp [unpaidPenalty]⟩
    | cons delta rest ih =>
      have attained := ih (balance := applyRewardPenaltyNat balance delta)
      by_cases paid : unpaidPenalty (applyRewardPenaltyNat balance delta) rest = 0
      · refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
        simp [unpaidPenalty, paid]
      · obtain ⟨k, inside, attained⟩ := attained
        refine ⟨k + 1, Nat.succ_le_succ inside, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, unpaidPenalty]
        unfold applyRewardPenaltyNat at *
        omega

/-- A checked run over delta sets ends at the natural run at one position. -/
theorem toNat_foldlM_addChecked_saturatingSub {deltas : List RewardsAndPenalties}
    {i : Nat} {balance result : Gwei}
    -- The checked run of the deltas at position `i` takes `balance` to `result`.
    (computed : deltas.foldlM (fun balance delta =>
      (addChecked balance (delta.rewards.getD i 0)).map
        fun raised => saturatingSub raised (delta.penalties.getD i 0)) balance = .ok result) :
    -- The natural run over the same rewards and penalties ends at the same value.
    result.toNat =
      (deltas.map fun delta => ((delta.rewards.getD i 0).toNat,
          (delta.penalties.getD i 0).toNat)).foldl
        applyRewardPenaltyNat balance.toNat := by
  induction deltas generalizing balance with
  | nil =>
    cases computed
    rfl
  | cons delta rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, next, folded⟩ := computed
    have mapped : (fun raised => saturatingSub raised (delta.penalties.getD i 0)) <$>
        addChecked balance (delta.rewards.getD i 0) = .ok middle := next
    obtain ⟨raised, added, rfl⟩ := map_ok_iff.mp mapped
    have sum := (addChecked_ok_iff.mp added).2
    rw [ih (balance := _) folded, List.map_cons, List.foldl_cons, applyRewardPenaltyNat,
      toNat_saturatingSub, sum]

/-- When a list of delta sets applies, a balance in the registry obeys an equation. -/
theorem foldlM_applyAllDeltas_balance_unpaid {deltas : List RewardsAndPenalties} {i : Nat}
    -- The position `i` is below the size of the registry.
    {balance : Gwei} (inside : i < state.validators.data.size)
    -- The balance at `i` is `balance`.
    (held : state.balances.data[i]? = some balance)
    -- Applying each set of deltas of the list in turn gives `after`.
    (computed : deltas.foldlM applyAllDeltas state = .ok after) :
    -- The balance at `i` after the fold is some `result`.
    ∃ result, after.balances.data[i]? = some result ∧
      -- The reward and the penalty of the validator in each set, in the order they apply.
      let amounts := deltas.map fun delta => ((delta.rewards.getD i 0).toNat,
          (delta.penalties.getD i 0).toNat)
      -- The final balance plus the penalties is the old one plus the rewards plus the unpaid total.
      result.toNat + (amounts.map Prod.snd).sum =
        balance.toNat + (amounts.map Prod.fst).sum + unpaidPenalty balance.toNat amounts := by
  obtain ⟨balances, checked, _⟩ := foldlM_applyAllDeltas_balances computed i
  rw [balances inside, held]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  rw [toNat_foldlM_addChecked_saturatingSub (checked inside balance held)]
  exact unpaidPenalty_balance _ _

/-- From Altair and after the first epoch, the unpaid total closes a balance after the step. -/
theorem processRewardsAndPenalties_balance_unpaid_of_altair {config : Config} {i : Nat}
    {balance : Gwei}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The current epoch is not the genesis epoch.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The position `i` is below the size of the registry.
    (inside : i < state.validators.data.size)
    -- The balance at `i` is `balance`.
    (held : state.balances.data[i]? = some balance)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after) :
    -- There are deltas of the flags, deltas of inactivity and a final balance `result`.
    ∃ raw flagDeltas inactivityDeltas result,
      -- The deltas of each flag, in the order of the flags, are `raw`.
      (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
        (getFlagIndexDeltas config state altair) = .ok raw ∧
      -- From PQ the applied flag deltas are the raw ones scaled for the orbit; before, the raw.
      (∀ pq : .pq ≤ fork, raw.mapM (scaleOrbitDeltas state pq) = .ok flagDeltas) ∧
      (¬.pq ≤ fork → flagDeltas = raw) ∧
      -- The inactivity deltas are `inactivityDeltas`.
      getInactivityPenaltyDeltas config state = .ok inactivityDeltas ∧
      -- The balance at `i` after the step is `result`.
      after.balances.data[i]? = some result ∧
      -- The reward and the penalty of the validator in each flag's set, then in the inactivity set.
      let amounts := (flagDeltas ++ [inactivityDeltas]).map fun delta =>
        ((delta.rewards.getD i 0).toNat, (delta.penalties.getD i 0).toNat)
      -- The final balance plus the penalties is the old one plus the rewards plus the unpaid total.
      result.toNat + (amounts.map Prod.snd).sum =
        balance.toNat + (amounts.map Prod.fst).sum + unpaidPenalty balance.toNat amounts := by
  obtain ⟨raw, flags, inactivity, flagged, scaled, unscaled, penalized, applied⟩ :=
    processRewardsAndPenalties_altair_steps altair later computed
  obtain ⟨result, found, unpaid⟩ := foldlM_applyAllDeltas_balance_unpaid inside held applied
  exact ⟨raw, flags, inactivity, result, flagged, scaled, unscaled, penalized, found, unpaid⟩

/-- Before Altair and after the first epoch, the unpaid total closes a balance after the step. -/
theorem processRewardsAndPenalties_balance_unpaid_of_lt_altair {config : Config} {i : Nat}
    {balance : Gwei}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The current epoch is not the genesis epoch.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The position `i` is below the size of the registry.
    (inside : i < state.validators.data.size)
    -- The balance at `i` is `balance`.
    (held : state.balances.data[i]? = some balance)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after) :
    -- There are some attestation deltas and a final balance `result`.
    ∃ rewards penalties result,
      -- The attestation deltas of the state are `rewards` and `penalties`.
      getAttestationDeltas config state before = .ok { rewards, penalties } ∧
      -- The balance at `i` after the step is `result`.
      after.balances.data[i]? = some result ∧
      -- The attestation deltas sum every reward and every penalty into one pair, applied once.
      let amounts := [((rewards.getD i 0).toNat, (penalties.getD i 0).toNat)]
      -- The final balance plus the penalty is the old one plus the reward plus the unpaid total.
      result.toNat + (amounts.map Prod.snd).sum =
        balance.toNat + (amounts.map Prod.fst).sum + unpaidPenalty balance.toNat amounts := by
  obtain ⟨rewards, penalties, deltas, balances⟩ :=
    processRewardsAndPenalties_balances_of_lt_altair before later computed
  obtain ⟨initial, found, fits, result⟩ := (balances i).1 inside
  obtain rfl : initial = balance := Option.some.inj (found.symm.trans held)
  refine ⟨rewards, penalties, _, deltas, result, ?_⟩
  dsimp only
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unpaidPenalty]
  rw [toNat_saturatingSub, toNat_add_of_lt fits]
  omega

/-! ## A bound on what the step adds -/

/-- Bounds at each position by a factor times a quotient bound the sum in the same way. -/
private theorem sum_map_mul_le {n scale factor divisor : Nat} {f g : Nat → Nat}
    (pointwise : ∀ j ∈ List.range n, f j * scale ≤ factor * (g j / divisor)) :
    ((List.range n).map f).sum * scale ≤ factor * (((List.range n).map g).sum / divisor) := by
  rw [← sum_map_mul_right]
  refine Nat.le_trans (sum_map_le_sum_map pointwise) ?_
  rw [sum_map_mul_left]
  exact Nat.mul_le_mul_left _ (sum_map_div_le _ _ _)

/-- The total that the base reward reads is at least the total active balance.

From PQ the active balance sums the attesting set.

From PQ the base reward total sums every active validator.

So from PQ this needs each member of an attesting set to be active at its epoch. -/
theorem le_getBaseRewardTotal {config : Config} {total baseTotal : Gwei}
    (activeSets : AttestingSetsActive state)
    (active : getTotalActiveBalance state = .ok total)
    (based : getBaseRewardTotal config state = .ok baseTotal) : total.toNat ≤ baseTotal.toNat := by
  unfold getBaseRewardTotal at based
  unfold getTotalActiveBalance at active
  obtain ⟨members, membersOk, summed⟩ := bind_ok_iff.mp active
  split at based
  · rename_i pq
    -- The stake marks every active position; the active balance marks only the set's members.
    unfold getTotalActiveStake at based
    obtain ⟨stakeIndices, listed, staked⟩ := bind_ok_iff.mp based
    rw [liftArith, mapError_ok_iff, mapM_ofNatChecked_eq_ok_iff] at listed
    obtain ⟨fits, rfl⟩ := listed
    obtain ⟨-, -, rfl⟩ := getTotalBalance_ok_iff.mp summed
    obtain ⟨-, -, rfl⟩ := getTotalBalance_ok_iff.mp staked
    have marks := (getTotalBalance_ok_iff.mp staked).2.1
    have smaller : sumMarked state.validators.data
          (markIndices state.validators.data.size members) ≤
        sumMarked state.validators.data (markIndices state.validators.data.size
          ((state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
            if isActiveValidator validator (getCurrentEpoch state) then some index
            else none).map Nat.toUInt64)) := by
      rw [sumMarked_eq_sum, sumMarked_eq_sum]
      refine sum_map_le_sum_map fun j range => ?_
      have lt := List.mem_range.mp range
      have read : state.validators.data[j]? = some state.validators.data[j] :=
        Array.getElem?_eq_getElem lt
      simp only [getElem?_markIndices, lt, ↓reduceIte, Option.getD_some, read, Option.map_some]
      split
      · rename_i marked
        simp only [List.any_eq_true, beq_iff_eq] at marked
        obtain ⟨index, member, same⟩ := marked
        -- From PQ the checked active indices are the members of the attesting set.
        simp only [getActiveValidatorIndicesChecked, pq, ↓reduceDIte, bind_ok_iff, pure,
          Except.pure, Except.ok.injEq] at membersOk
        obtain ⟨attestingSet, setRead, rfl⟩ := membersOk
        have isActive := activeSets pq _ attestingSet setRead index member
          state.validators.data[j] (by rw [same]; exact read)
        have chosen : j ∈ state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
            if isActiveValidator validator (getCurrentEpoch state) then some index else none :=
          List.mem_filterMap.mpr ⟨(state.validators.data[j], j),
            List.mem_zipIdx_iff_getElem?.mpr (by simp [read]), by simp [isActive]⟩
        have small := fits j chosen
        have listed : ((state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
              if isActiveValidator validator (getCurrentEpoch state) then some index
              else none).map Nat.toUInt64).any (·.toNat == j) = true := by
          simp only [List.any_eq_true, List.mem_map, beq_iff_eq]
          exact ⟨j.toUInt64, ⟨j, chosen, rfl⟩, by
            rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]⟩
        simp [listed]
      · exact Nat.zero_le _
    have fit := (getTotalBalance_ok_iff.mp summed).2.1
    have floored : ∀ small large : Nat, small < 2 ^ 64 → large < 2 ^ 64 → small ≤ large →
        (max preset.EFFECTIVE_BALANCE_INCREMENT small.toUInt64).toNat ≤
          (max preset.EFFECTIVE_BALANCE_INCREMENT large.toUInt64).toNat := by
      intro small large smallFit largeFit le
      rw [UInt64.toNat_max, UInt64.toNat_max, Nat.toUInt64_eq, Nat.toUInt64_eq,
        UInt64.toNat_ofNat_of_lt' smallFit, UInt64.toNat_ofNat_of_lt' largeFit]
      simp only [Nat.max_def]
      split <;> split <;> omega
    exact floored _ _ fit marks smaller
  · unfold getTotalActiveBalance at based
    rw [membersOk] at based
    obtain rfl := Except.ok.inj (summed.symm.trans based)
    exact Nat.le_refl _

/-- A larger total gives a base reward per increment, at most the one of the smaller total. -/
theorem getBaseRewardPerIncrement_le_of_le {small large perIncrement : Gwei}
    (le : small.toNat ≤ large.toNat)
    (per : getBaseRewardPerIncrement preset small = .ok perIncrement) :
    ∃ perLarge, getBaseRewardPerIncrement preset large = .ok perLarge ∧
      perLarge.toNat ≤ perIncrement.toNat := by
  unfold getBaseRewardPerIncrement liftArith at per ⊢
  simp only [mapError_ok_iff, bind_ok_iff] at per ⊢
  obtain ⟨product, productOk, quotient⟩ := per
  obtain ⟨nonzero, value⟩ := divChecked_ok_iff.mp quotient
  -- The square root grows with the total, so it stays nonzero.
  have roots : (integerSquareroot small).toNat ≤ (integerSquareroot large).toNat := by
    exact (le_integerSquareroot_iff large _).mp
      (Nat.le_trans (integerSquareroot_spec small).1 le)
  have positive : 0 < (integerSquareroot small).toNat :=
    Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp (by simpa using zero))
  have nonzero' : integerSquareroot large ≠ 0 := fun zero => by
    have := congrArg UInt64.toNat zero
    simp only [UInt64.toNat_zero] at this
    omega
  refine ⟨product / integerSquareroot large, ⟨product, productOk, ?_⟩, ?_⟩
  · exact divChecked_ok_iff.mpr ⟨nonzero', rfl⟩
  · rw [UInt64.toNat_div, value]
    exact Nat.div_le_div_left roots positive

/-- From Altair, a flag's rewards sum to at most its weight in the base reward per increment. -/
theorem getFlagIndexDeltas_rewards_le
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- Each position of the registry fits 64 bits.
    (indexable : state.RegistryIndexable)
    -- The deltas of the flag are `rewards` and `penalties`.
    (computed : getFlagIndexDeltas config state altair flagIndex = .ok { rewards, penalties })
    {participating : List ValidatorIndex}
    -- The active unslashed validators that set the flag in the previous epoch are `participating`.
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    {participatingBalance total baseBalance perIncrement : Gwei}
    -- The total balance of `participating` is `participatingBalance`.
    (weighed : getTotalBalance state participating = .ok participatingBalance)
    -- The balance that scales the flag rewards is `total`.
    --
    -- Before PQ it is the total active balance, and from PQ it reads the previous epoch's set.
    (active : flagRewardBalance state = .ok total)
    -- The base reward total is `baseBalance`, which can differ from `total` from PQ.
    (baseRead : getBaseRewardTotal config state = .ok baseBalance)
    -- The base reward per increment is `perIncrement`.
    (per : getBaseRewardPerIncrement preset baseBalance = .ok perIncrement) :
    -- The rewards of the flag are summed over the positions of the registry.
    ((List.range state.validators.data.size).map fun index =>
        (rewards.getD index 0).toNat).sum *
        -- Both sides carry 64 per active increment, so with none the bound says nothing.
        --
        -- The 64: Altair beacon chain specification, §Constants, Incentivization weights.
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      -- The bound is the weight of the flag times the base reward per increment.
      (participationFlagWeight fork flagIndex).toNat * perIncrement.toNat *
        -- It is multiplied by the participating increments squared, which can exceed the active.
        (participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 := by
  obtain ⟨named, small, balance⟩ := getTotalBalance_ok_iff.mp weighed
  -- The effective balance of each validator that set the flag, and zero elsewhere.
  let marked : Nat → Nat := fun j =>
    if ((markIndices state.validators.data.size participating)[j]?).getD false then
      ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0
    else 0
  have pointwise : ∀ j ∈ List.range state.validators.data.size,
      (rewards.getD j 0).toNat *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
        (participationFlagWeight fork flagIndex).toNat * perIncrement.toNat *
          (participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
          (marked j / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
    intro j _
    by_cases present : ∃ participant ∈ participating, participant.toNat = j
    · obtain ⟨participant, member, rfl⟩ := present
      obtain ⟨baseTotal, base, leak, baseTotalOk, based, -, reward⟩ :=
        getFlagIndexDeltas_reward indexable computed flagged weighed active member
      obtain rfl : baseTotal = baseBalance := Except.ok.inj (baseTotalOk.symm.trans baseRead)
      obtain ⟨validator, _, found, read, value⟩ := getBaseReward_eq_mul_of_altair altair based
      obtain rfl := Except.ok.inj (per.symm.trans read)
      have mark :
          ((markIndices state.validators.data.size participating)[participant.toNat]?).getD false =
            true := by
        rw [getElem?_markIndices]
        simp only [named participant member, ↓reduceIte, Option.getD_some, List.any_eq_true,
          beq_iff_eq]
        exact ⟨participant, member, rfl⟩
      have height : marked participant.toNat = validator.effectiveBalance.toNat := by
        simp only [marked, mark, ↓reduceIte, found, Option.map_some, Option.getD_some]
      rw [reward, height]
      split
      · simp
      · refine Nat.le_trans (Nat.div_mul_le_self _ _) ?_
        rw [value]
        exact Nat.le_of_eq (by ac_rfl)
    · have absent : ∀ participant ∈ participating, participant.toNat ≠ j :=
        fun participant member same => present ⟨participant, member, same⟩
      rw [getFlagIndexDeltas_absent computed flagged absent]
      simp
  -- The marked effective balances add up to at most the balance that set the flag.
  have whole : ((List.range state.validators.data.size).map marked).sum ≤
      participatingBalance.toNat := by
    have covers : sumMarked state.validators.data
        (markIndices state.validators.data.size participating) ≤ participatingBalance.toNat := by
      rw [balance, UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      exact Nat.le_max_right _ _
    rw [sumMarked_eq_sum] at covers
    exact covers
  refine Nat.le_trans (sum_map_mul_le pointwise) ?_
  rw [Nat.pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right whole)

/-- A measure of states that the deltas at one position raise by at most the reward there.

The sum of the balances is one. -/
def DeltasRaise (measure : BeaconState preset fork → Nat) : Prop :=
  ∀ {rewards penalties : Array Gwei} {index : Nat} {state after : BeaconState preset fork},
    applyDeltas rewards penalties state index = .ok after →
      measure after ≤ measure state + (rewards.getD index 0).toNat

/-- Applying the deltas of one validator raises the sum of the balances by at most its reward. -/
theorem deltasRaise_balanceSum : DeltasRaise (preset := preset) (fork := fork) balanceSum := by
  intro rewards penalties index state after computed
  obtain ⟨_, _, _, inside, fits, rfl⟩ := applyDeltas_eq_ok_iff.mp computed
  unfold balanceSum BeaconState.putBalance
  simp only [Array.toList_set, List.map_set]
  have replaced := sum_set_add (l := state.balances.data.toList.map (·.toNat))
    (i := index) (by simpa using inside)
    (saturatingSub (state.balances.data[index] + rewards.getD index 0)
      (penalties.getD index 0)).toNat
  simp only [List.getElem_map, Array.getElem_toList] at replaced
  have value : (saturatingSub (state.balances.data[index] + rewards.getD index 0)
      (penalties.getD index 0)).toNat = state.balances.data[index].toNat +
        (rewards.getD index 0).toNat - (penalties.getD index 0).toNat := by
    rw [toNat_saturatingSub, toNat_add_of_lt fits]
  omega

/-- The deltas at some positions raise such a measure by at most their rewards. -/
theorem DeltasRaise.foldlM_applyDeltas_le {measure : BeaconState preset fork → Nat}
    (raise : DeltasRaise measure) {rewards penalties : Array Gwei} :
    ∀ {indices : List Nat} {state after : BeaconState preset fork},
      indices.foldlM (applyDeltas rewards penalties) state = .ok after →
        measure after ≤ measure state +
          (indices.map fun index => (rewards.getD index 0).toNat).sum
  | [], state, after, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | index :: rest, state, after, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨next, step, folded⟩ := computed
    have first := raise step
    have others := raise.foldlM_applyDeltas_le folded
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The deltas at some positions raise the sum of the balances by at most their rewards. -/
theorem balanceSum_foldlM_applyDeltas_le {rewards penalties : Array Gwei} {indices : List Nat}
    {state after : BeaconState preset fork}
    (computed : indices.foldlM (applyDeltas rewards penalties) state = .ok after) :
    balanceSum after ≤ balanceSum state +
      (indices.map fun index => (rewards.getD index 0).toNat).sum :=
  deltasRaise_balanceSum.foldlM_applyDeltas_le computed

/-- Deltas applied in turn raise such a measure by at most all their rewards. -/
private theorem DeltasRaise.foldlM_applyAllDeltas_le {measure : BeaconState preset fork → Nat}
    (raise : DeltasRaise measure) :
    ∀ {deltas : List RewardsAndPenalties} {state after : BeaconState preset fork},
      deltas.foldlM applyAllDeltas state = .ok after →
        measure after ≤ measure state + (deltas.map fun delta =>
          ((List.range state.validators.data.size).map fun index =>
            (delta.rewards.getD index 0).toNat).sum).sum
  | [], state, after, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | delta :: rest, state, after, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨next, step, folded⟩ := computed
    have first : measure next ≤ measure state +
        ((List.range state.validators.data.size).map fun index =>
          (delta.rewards.getD index 0).toNat).sum :=
      raise.foldlM_applyDeltas_le step
    have others := raise.foldlM_applyAllDeltas_le folded
    rw [(sameSizes_applyAllDeltas step).1] at others
    simp only [List.map_cons, List.sum_cons]
    omega

/-- From Altair, the step raises a measure of states by at most the sum of three bounds. -/
theorem processRewardsAndPenalties_measure_le {config : Config}
    -- The deltas at one position raise `measure` by at most the reward there.
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before PQ: from PQ the orbit scales its flag deltas.
    (before : fork < .pq)
    -- Each position of the registry fits 64 bits.
    (indexable : state.RegistryIndexable)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- The total active balance of the current epoch is `total`.
    {total perIncrement : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The base reward per increment is `perIncrement`.
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- Each flag has as `indices` the active unslashed validators that set it in the previous epoch.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        -- Their total balance is the participating balance of the flag.
        getTotalBalance state indices = .ok (participatingBalance flagIndex)) :
    -- The scaled measure after the step is at most the scaled measure before plus the bounds.
    measure after *
        -- Both sides carry 64 per active increment, so with none the bound says nothing.
        --
        -- The 64: Altair beacon chain specification, §Constants, Incentivization weights.
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      measure state *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) +
        ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
          -- Each bound is the weight of its flag in the base reward per increment.
          PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
            -- It is multiplied by the increments that set the flag in the previous epoch, squared.
            ((participatingBalance flagIndex).toNat /
              -- That count can exceed the active count, and the bounds of all flags are summed.
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact Nat.le_add_right _ _
  obtain ⟨raw, flagDeltas, ⟨inactivityRewards, inactivityPenalties⟩, flagged, -, unscaled,
    penalized, applied⟩ := processRewardsAndPenalties_altair_steps altair genesis computed
  obtain rfl := unscaled (Nat.not_le_of_lt before)
  have raised := raise.foldlM_applyAllDeltas_le applied
  -- The inactivity deltas hold no reward.
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, getInactivityPenaltyDeltas_rewards penalized, UInt64.toNat_zero, List.map_const',
    List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero] at raised
  have flags : (flagDeltas.map fun deltas =>
      ((List.range state.validators.data.size).map fun index =>
        (deltas.rewards.getD index 0).toNat).sum *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat)).sum ≤
      ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
        PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
          ((participatingBalance flagIndex).toNat /
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum := by
    refine sum_map_le_sum_map_of_mapM_ok ?_ flagged
    rintro flagIndex ⟨rewards, penalties⟩ step
    obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
    have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
    simpa [participationFlagWeight, notPq] using
      getFlagIndexDeltas_rewards_le indexable step listed weighs
        (by simpa [flagRewardBalance, notPq] using active)
        (getBaseRewardTotal_of_lt_pq before ▸ active) per
  have scaled := Nat.mul_le_mul_right
    (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) raised
  rw [Nat.add_mul, ← sum_map_mul_right _ _ flagDeltas] at scaled
  exact Nat.le_trans scaled (Nat.add_le_add_left flags _)

/-- From Altair, the step raises the sum of the balances by at most the sum of three bounds. -/
theorem processRewardsAndPenalties_balanceSum_le {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before PQ: from PQ the orbit scales its flag deltas.
    (before : fork < .pq)
    -- Each position of the registry fits 64 bits.
    (indexable : state.RegistryIndexable)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- The total active balance of the current epoch is `total`.
    {total perIncrement : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The base reward per increment is `perIncrement`.
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- Each flag has as `indices` the active unslashed validators that set it in the previous epoch.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        -- Their total balance is the participating balance of the flag.
        getTotalBalance state indices = .ok (participatingBalance flagIndex)) :
    -- The scaled balance sum after the step is at most the scaled sum before plus the bounds.
    balanceSum after *
        -- Both sides carry 64 per active increment, so with none the bound says nothing.
        --
        -- The 64: Altair beacon chain specification, §Constants, Incentivization weights.
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      balanceSum state *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) +
        ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
          -- Each bound is the weight of its flag in the base reward per increment.
          PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
            -- It is multiplied by the increments that set the flag in the previous epoch, squared.
            ((participatingBalance flagIndex).toNat /
              -- That count can exceed the active count, and the bounds of all flags are summed.
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum :=
  processRewardsAndPenalties_measure_le deltasRaise_balanceSum altair before indexable computed
    active per weighed

/-- The weights of the three flags add up to 54.

The Altair beacon chain specification sets the weights, §Constants, Incentivization weights. -/
private theorem sum_flag_weights :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat).sum = 54 := by
  decide

/-- From Altair, the rewards pass raises a measure by at most 54/64 of the base rewards.

The Altair beacon chain specification sets the weights, §Constants, Incentivization weights. -/
theorem processRewardsAndPenalties_measure_le_of_participating_le {config : Config}
    -- The deltas at one position raise `measure` by at most the reward there.
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before PQ: from PQ the orbit scales its flag deltas.
    (before : fork < .pq)
    -- Each position of the registry fits 64 bits.
    (indexable : state.RegistryIndexable)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- The total active balance of the current epoch is `total`.
    {total perIncrement : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The base reward per increment is `perIncrement`.
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- Each flag has as `indices` the active unslashed validators that set it in the previous epoch.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        -- Their total balance is the participating balance of the flag.
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag has a participating balance above `total`.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- The increment is above zero.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :
    -- The measure rises by at most `increments * perIncrement * 54 / 64`.
    measure after ≤ measure state +
      -- Here `increments` is the number of whole increments in `total`.
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat * 54 / 64 := by
  have bound :=
    processRewardsAndPenalties_measure_le raise altair before indexable computed active per weighed
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [denominator] at bound
  have positive : 0 < total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_pos (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))) increment
  -- Each flag counts at most every active increment.
  have flags : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
        ((participatingBalance flagIndex).toNat /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum ≤
      ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
        PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat).sum *
        (perIncrement.toNat * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat))) := by
    rw [← sum_map_mul_right]
    refine sum_map_le_sum_map fun flagIndex _ => ?_
    have share : (participatingBalance flagIndex).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
      Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (kept flagIndex))
    rw [Nat.pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul share share))
  rw [sum_flag_weights] at flags
  -- From here on the active increments are one number, and the rest rearranges products.
  generalize total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = increments at *
  have combined : measure after * 64 * increments ≤
      (measure state * 64 + increments * perIncrement.toNat * 54) * increments := by
    calc measure after * 64 * increments = measure after * (increments * 64) := by ac_rfl
      _ ≤ measure state * (increments * 64) +
          54 * (perIncrement.toNat * (increments * increments)) :=
        Nat.le_trans bound (Nat.add_le_add_left flags _)
      _ = (measure state * 64 + increments * perIncrement.toNat * 54) * increments := by
        rw [Nat.add_mul]
        ac_rfl
  have cancelled := Nat.le_of_mul_le_mul_right combined positive
  omega

/-- From Altair, the rewards pass raises the balance sum by at most 54/64 of the base rewards.

The Altair beacon chain specification sets the weights, §Constants, Incentivization weights. -/
theorem processRewardsAndPenalties_balanceSum_le_of_participating_le {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before PQ: from PQ the orbit scales its flag deltas.
    (before : fork < .pq)
    -- Each position of the registry fits 64 bits.
    (indexable : state.RegistryIndexable)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- The total active balance of the current epoch is `total`.
    {total perIncrement : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The base reward per increment is `perIncrement`.
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- Each flag has as `indices` the active unslashed validators that set it in the previous epoch.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        -- Their total balance is the participating balance of the flag.
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag has a participating balance above `total`.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- The increment is above zero.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :
    -- The sum of the balances rises by at most `increments * perIncrement * 54 / 64`.
    balanceSum after ≤ balanceSum state +
      -- Here `increments` is the number of whole increments in `total`.
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat * 54 / 64 :=
  processRewardsAndPenalties_measure_le_of_participating_le deltasRaise_balanceSum altair before
    indexable computed active per weighed kept increment

end EthLib.Consensus
