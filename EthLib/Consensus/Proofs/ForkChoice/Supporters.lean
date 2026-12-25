module

public import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
public import EthLib.Consensus.Proofs.Transition.FfgStake

/-!
# Proofs: the supporters of a node and their stake

The supporters of a node are the voters of fork choice in a state whose vote counts for it.

Before PQ they are active and not slashed in that state.

From PQ they are the unslashed validators of `getForkChoiceIndices`.

Their stake, by effective balance, is the store's votes for the node, at every fork.

That needs each position of the state's registry to fit a 64-bit index, so that indices stay apart.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {fork : Fork}

/-- Take an index that names a validator counting in the active stake and not slashed.

Then it is in the unslashed active list.

It counts when it is active before PQ, and when it attests from PQ. -/
theorem mem_unslashedActiveBalances_of_found {state : BeaconState preset fork} {v : ValidatorIndex}
    {validator : Validator} (found : state.validators.data[v.toNat]? = some validator)
    (attesting : isAttestingAtFork state v validator (getCurrentEpoch state) = true)
    (slashed : validator.slashed = false) :
    v ∈ (unslashedActiveList state).map (·.1) := by
  simp only [List.mem_map, unslashedActiveList, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists]
  have inside : v.toNat < state.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨v, validator.effectiveBalance, ⟨validator, v.toNat,
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using found), ?_, ?_⟩, rfl⟩
  · rw [listActiveAt_eq inside v.toNat_lt, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    simp [attesting, slashed]
  · simp

/-- Each index of the unslashed active list is an active index of the same state.

Both lists read the same registry position, so the registry needs no bound. -/
theorem mem_getActiveValidatorIndices_of_mem_unslashedActiveBalances
    {state : BeaconState preset fork} {v : ValidatorIndex}
    (member : v ∈ (unslashedActiveList state).map (·.1)) :
    v ∈ getActiveValidatorIndices state (getCurrentEpoch state) := by
  simp only [List.mem_map, unslashedActiveList, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at member
  obtain ⟨_, _, ⟨validator, position, inZip, flags, same⟩, rfl⟩ := member
  cases same
  simp only [Bool.and_eq_true] at flags
  by_cases pq : Fork.pq ≤ fork
  · -- From PQ the mark at the position comes from an active index that names it.
    have inside : position < state.validators.data.size := by
      simpa using (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp inZip)).1
    have marked := flags.1
    simp only [listActiveAt, pq, ↓reduceIte, Array.getD_eq_getD_getElem?, getElem?_markIndices,
      inside, Option.getD_some, List.any_eq_true] at marked
    obtain ⟨index, listed, named⟩ := marked
    have same : index = position.toUInt64 := by
      rw [← beq_iff_eq.mp named, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    exact same ▸ listed
  · -- Before PQ both lists test the validator at the position.
    have active : isActiveValidator validator (getCurrentEpoch state) = true := by
      simpa [listActiveAt, pq] using flags.1
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, List.mem_filterMap]
    exact ⟨(validator, position), inZip, ite_eq_left active⟩

/-- Take an index that names a validator that counts in the active stake and is not slashed.

Then the index is in the unslashed active list.

It counts when it is active before PQ, and when it attests from PQ.

Each position of the registry must fit a 64-bit index, so that indices keep their value. -/
theorem mem_unslashedActiveBalances_iff {state : BeaconState preset fork}
    (indexable : state.RegistryIndexable) {v : ValidatorIndex} :
    v ∈ (unslashedActiveList state).map (·.1) ↔
      ∃ validator, state.validators.data[v.toNat]? = some validator ∧
        isAttestingAtFork state v validator (getCurrentEpoch state) = true ∧
          validator.slashed = false := by
  refine ⟨fun member => ?_, fun ⟨validator, found, attesting, slashed⟩ =>
    mem_unslashedActiveBalances_of_found found attesting slashed⟩
  simp only [List.mem_map, unslashedActiveList, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at member
  obtain ⟨_, _, ⟨validator, position, inZip, flags, same⟩, rfl⟩ := member
  cases same
  have found := List.mem_zipIdx_iff_getElem?.mp inZip
  have lt : position < state.validators.data.size := by
    simpa using (List.getElem?_eq_some_iff.mp found).1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
  have small : position < 2 ^ 64 := Nat.lt_of_lt_of_le lt indexable
  rw [listActiveAt_eq lt small] at flags
  refine ⟨validator, ?_, flags.1, flags.2⟩
  rw [toNat_toUInt64_of_indexable indexable lt]
  simpa using found

namespace Store

variable (store : Store preset fork)

/-- The validators whose votes the store counts for a node, from a state.

They are the voters read by `forkChoiceBalances` whose latest vote counts for the node.

A state whose voters cannot be read has none. -/
def supportersOf (state : BeaconState preset fork) (node : ForkChoiceNode) :
    Finset ValidatorIndex :=
  match forkChoiceBalances state with
  | .ok balances => ((balances.filter (store.voteCountsFor node ·.1)).map (·.1)).toFinset
  | .error _ => ∅

/-- From PQ each fork-choice voter is in the current attesting set's core (`b9cc5af44`). -/
theorem attesting_of_mem_getForkChoiceIndices {state : BeaconState preset fork} {pq : .pq ≤ fork}
    {indices : List ValidatorIndex} (read : getForkChoiceIndices state pq = .ok indices)
    {v : ValidatorIndex} (member : v ∈ indices) (validator : Validator) :
    isAttestingAtFork state v validator (getCurrentEpoch state) = true := by
  cases setOk : getAttestingSet state pq (getCurrentEpoch state) with
  | error e => simp [getForkChoiceIndices, setOk, Except.mapError, bind, Except.bind] at read
  | ok attestingSet =>
    have same : attestingSet.core.data.toList = indices := by
      simpa [getForkChoiceIndices, setOk, Except.mapError, bind, Except.bind, pure, Except.pure]
        using read
    rw [← same] at member
    have attests : v ∈ attestingSet.members :=
      Base.mem_mergeSort.mpr (List.mem_append.mpr (.inl member))
    simpa [isAttestingAtFork, getActiveValidatorIndices, pq, setOk, List.contains_iff_mem]
      using attests

variable {store}

/-- A read of the voters is the unslashed list of the state.

Before PQ that list is by activity, and from PQ by the indices of `getForkChoiceIndices`. -/
theorem forkChoiceBalances_ok_cases {state : BeaconState preset fork}
    {balances : List (ValidatorIndex × Gwei)}
    (read : forkChoiceBalances state = .ok balances) :
    (¬ Fork.pq ≤ fork ∧ balances = unslashedBalancesOf state none) ∨
      ∃ (pq : .pq ≤ fork) (indices : List ValidatorIndex),
        getForkChoiceIndices state pq = .ok indices ∧
          balances = unslashedBalancesOf state (some indices) := by
  unfold forkChoiceBalances at read
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceDIte, bind, Except.bind] at read
    cases indicesOk : getForkChoiceIndices state pq with
    | error e => simp [indicesOk] at read
    | ok indices =>
      simp only [indicesOk, pure, Except.pure, Except.ok.injEq] at read
      exact .inr ⟨pq, indices, indicesOk, read.symm⟩
  · simp only [pq, ↓reduceDIte, unslashedActiveBalances, ↓reduceIte, bind, Except.bind, pure,
      Except.pure, Except.mapError, Except.ok.injEq] at read
    exact .inl ⟨pq, read.symm⟩

/-- An index of the unslashed list of a state names a validator there that is not slashed.

It is counted: by a voter list, a member of it, and without one, active in the epoch. -/
theorem mem_unslashedBalancesOf {state : BeaconState preset fork}
    -- The registry positions fit 64-bit indices, and there may be a list of voters.
    (indexable : state.RegistryIndexable) {voters : Option (List ValidatorIndex)}
    -- The validator `v` is in the unslashed balances that the voters select.
    {v : ValidatorIndex} (member : v ∈ (unslashedBalancesOf state voters).map (·.1)) :
    -- The registry holds a validator at `v`.
    ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      -- That validator is not slashed.
      validator.slashed = false ∧
      -- The voters name `v`, or without a list its validator is active in the current epoch.
      (match voters with
        | some indices => v ∈ indices
        | none => isActiveValidator validator (getCurrentEpoch state) = true) := by
  simp only [List.mem_map, unslashedBalancesOf_eq, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at member
  obtain ⟨_, _, ⟨validator, position, inZip, flags, same⟩, rfl⟩ := member
  cases same
  have found := List.mem_zipIdx_iff_getElem?.mp inZip
  have lt : position < state.validators.data.size := by
    simpa using (List.getElem?_eq_some_iff.mp found).1
  have back : position.toUInt64.toNat = position := toNat_toUInt64_of_indexable indexable lt
  refine ⟨validator, by rw [back]; simpa using found, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
  refine ⟨flags.2, ?_⟩
  cases voters with
  | none => simpa using flags.1
  | some indices =>
    have marked := flags.1
    simp only [Option.map_some, Array.getD_eq_getD_getElem?, getElem?_markIndices, lt,
      ↓reduceIte, Option.getD_some, List.any_eq_true, beq_iff_eq] at marked
    obtain ⟨w, wMember, wEq⟩ := marked
    have : w = position.toUInt64 := by
      rw [← wEq, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    exact this ▸ wMember

/-- The stake of the supporters of a node is the sum of the balances whose vote counts for it.

The balances are the voters that `forkChoiceBalances` reads, at every fork.

A validator weighs its effective balance in the state.

Each position of the state's registry must fit a 64-bit index. -/
theorem stake_supportersOf_eq_sum {node : ForkChoiceNode}
    {state : BeaconState preset fork} {balances : List (ValidatorIndex × Gwei)}
    (indexable : state.RegistryIndexable)
    (read : forkChoiceBalances state = .ok balances) :
    stake (fun v => balanceAt state v.toNat) (store.supportersOf state node) =
      (balances.map fun entry =>
        if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum := by
  obtain ⟨voters, rfl⟩ : ∃ voters, balances = unslashedBalancesOf state voters := by
    rcases forkChoiceBalances_ok_cases read with ⟨-, rfl⟩ | ⟨-, indices, -, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some indices, rfl⟩
  set entries := unslashedBalancesOf state voters
  -- Each entry is a position of the registry with its effective balance.
  have balance : ∀ entry ∈ entries, balanceAt state entry.1.toNat = entry.2.toNat := by
    rintro ⟨index, gwei⟩ member
    simp only [entries, unslashedBalancesOf_eq, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at member
    obtain ⟨validator, i, inZip, -, rfl, rfl⟩ := member
    have found := (List.mem_zipIdx_iff_getElem?.mp inZip)
    have lt : i < state.validators.data.size := by
      simpa using (List.getElem?_eq_some_iff.mp found).1
    rw [toNat_toUInt64_of_indexable indexable lt]
    simp [balanceAt, by simpa using found]
  -- The positions are distinct, since each fits a 64-bit index.
  have distinct : (entries.map (·.1)).Nodup := by
    have base : state.validators.data.toList.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
      have := List.pairwise_lt_range' (s := 0) (n := state.validators.data.toList.length)
      rw [← List.zipIdx_map_snd 0] at this
      exact List.pairwise_map.mp this
    have fits : ∀ entry ∈ state.validators.data.toList.zipIdx, entry.2 < 2 ^ 64 := by
      intro entry member
      have inside : entry.2 < state.validators.data.size := by
        simpa using (List.mem_zipIdx' member).1
      exact Nat.lt_of_lt_of_le inside indexable
    simp only [entries, unslashedBalancesOf_eq, List.map_filterMap]
    refine (List.Pairwise.filterMap _ ?_ (List.Pairwise.and_mem.mp base)).imp UInt64.ne_of_lt
    rintro ⟨v, i⟩ ⟨w, j⟩ ⟨mi, mj, lt⟩ a ha b hb
    dsimp only at ha hb
    simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some] at ha hb
    obtain ⟨_, ⟨-, ha⟩, rfl⟩ := ha
    obtain ⟨_, ⟨-, hb⟩, rfl⟩ := hb
    simp only [Option.some.injEq] at ha hb
    subst ha hb
    dsimp only
    rw [UInt64.lt_iff_toNat_lt, Nat.toUInt64_eq, Nat.toUInt64_eq,
      UInt64.toNat_ofNat_of_lt' (fits _ mi), UInt64.toNat_ofNat_of_lt' (fits _ mj)]
    exact lt
  have chosen := ((List.filter_sublist (p := fun entry : ValidatorIndex × Gwei =>
    store.voteCountsFor node entry.1) (l := entries)).map (·.1)).nodup distinct
  rw [supportersOf, read, stake, List.sum_toFinset _ chosen, List.map_map]
  exact (congrArg List.sum (List.map_congr_left (g := fun entry => entry.2.toNat)
    fun entry member => balance entry (List.mem_of_mem_filter member))).trans
      (by simpa using (EthLib.Base.sum_map_ite_eq_sum_filter
        (fun entry => store.voteCountsFor node entry.1 = true) _ entries).symm)

/-- The votes that the store counts for a node are the stake of its supporters, at every fork.

A validator weighs its effective balance in the state.

Each position of the state's registry must fit a 64-bit index. -/
theorem stake_supportersOf {node : ForkChoiceNode} {state : BeaconState preset fork}
    {score : Gwei} (indexable : state.RegistryIndexable)
    (computed : store.getAttestationScore node state = .ok score) :
    stake (fun v => balanceAt state v.toNat) (store.supportersOf state node) =
      score.toNat := by
  -- A computed score read the voters, and its votes sum over them.
  obtain ⟨balances, read⟩ := store.forkChoiceBalances_ok_of_getAttestationScore computed
  rw [stake_supportersOf_eq_sum indexable read,
    store.getAttestationScore_toNat_eq_sum read computed]

/-- A supporter is an index of the voters that `forkChoiceBalances` reads. -/
theorem mem_supportersOf {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex}
    (member : v ∈ store.supportersOf state node) :
    ∃ balances, forkChoiceBalances state = .ok balances ∧
      v ∈ balances.map (·.1) ∧ store.voteCountsFor node v = true := by
  unfold supportersOf at member
  split at member
  · rename_i balances read
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at member
    obtain ⟨⟨index, gwei⟩, ⟨inside, counts⟩, rfl⟩ := member
    exact ⟨balances, read, List.mem_map.mpr ⟨_, inside, rfl⟩, counts⟩
  · simp at member

/-- The vote of each supporter of a node counts for that node. -/
theorem voteCountsFor_of_mem_supportersOf {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex}
    (member : v ∈ store.supportersOf state node) :
    store.voteCountsFor node v = true := by
  obtain ⟨-, -, -, counts⟩ := mem_supportersOf member
  exact counts

/-- A supporter is held by the state that it counts in, and counts in its active stake.

Before PQ it is active there.

From PQ it belongs to the current attesting set's core.

Each position of the state's registry must fit a 64-bit index. -/
theorem attesting_of_mem_supportersOf {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex} (indexable : state.RegistryIndexable)
    (member : v ∈ store.supportersOf state node) :
    ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      isAttestingAtFork state v validator (getCurrentEpoch state) = true := by
  obtain ⟨balances, read, listed, -⟩ := mem_supportersOf member
  rcases forkChoiceBalances_ok_cases read with ⟨notPq, rfl⟩ | ⟨pq, indices, indicesOk, rfl⟩
  · obtain ⟨validator, found, -, active⟩ := mem_unslashedBalancesOf indexable listed
    exact ⟨validator, found, by simpa [isAttestingAtFork, notPq] using active⟩
  · obtain ⟨validator, found, -, voter⟩ := mem_unslashedBalancesOf indexable listed
    exact ⟨validator, found, attesting_of_mem_getForkChoiceIndices indicesOk voter validator⟩

/-- A supporter is active in the state that it counts in.

Each position of the state's registry must fit a 64-bit index.

From PQ each member of an attesting set must be active at its epoch. -/
theorem isActiveAt_of_mem_supportersOf {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex} (indexable : state.RegistryIndexable)
    (activeSets : AttestingSetsActive state)
    (member : v ∈ store.supportersOf state node) :
    isActiveAt state (getCurrentEpoch state) v.toNat = true := by
  obtain ⟨validator, found, active⟩ := attesting_of_mem_supportersOf indexable member
  simp [isActiveAt, found, isActiveValidator_of_isAttestingAtFork activeSets found active]

end Store

end EthLib.Consensus
