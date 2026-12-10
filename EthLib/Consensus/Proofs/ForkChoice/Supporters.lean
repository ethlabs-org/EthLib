module

public import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
public import EthLib.Consensus.Proofs.Transition.FfgStake

/-!
# Proofs: the supporters of a node and their stake

The supporters of a node are the voters of fork choice in a state whose vote counts for it.

Before PQ they are active and not slashed in that state; from PQ they are the unslashed validators
of `getForkChoiceIndices`.

Their stake, by effective balance, is the store's votes for the node, at every fork.

That needs the registry of the state within the limit of the preset, so that indices stay apart.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {fork : Fork}

/-- An index that names a validator counting in the active stake and not slashed is in the
unslashed active list.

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

/-- An index is in the unslashed active list when it names a validator that counts in the active
stake and is not slashed.

It counts when it is active before PQ, and when it attests from PQ.

The registry must stay within the limit of the preset, so that indices keep their value. -/
theorem mem_unslashedActiveBalances_iff {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) {v : ValidatorIndex} :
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
  have small : position < 2 ^ 64 := by
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    have bound : state.validators.data.size ≤ _ := within
    omega
  rw [listActiveAt_eq lt small] at flags
  refine ⟨validator, ?_, flags.1, flags.2⟩
  rw [toNat_toUInt64_of_lt within lt]
  simpa using found

namespace Store

variable (store : Store preset fork)

/-- The validators whose votes the store counts for a node, from a state.

They are the voters of fork choice in that state, as `forkChoiceBalances` reads them, whose
latest vote counts for the node. A state whose voters cannot be read has none. -/
def supportersOf (config : Config) (state : BeaconState preset fork) (node : ForkChoiceNode) :
    Finset ValidatorIndex :=
  match store.forkChoiceBalances config state with
  | .ok balances => ((balances.filter (store.voteCountsFor node ·.1)).map (·.1)).toFinset
  | .error _ => ∅

/-- From PQ the voters of fork choice in a state attest in its epoch.

On time the voters are the attesting sets of the state's epoch and the next, and when the state is
delayed the core of its epoch; neither is shown to attest in the epoch, so readers take this
premise (r684, r708). Before PQ it holds by `ForkChoiceVotersAttest.of_lt`. -/
def ForkChoiceVotersAttest (config : Config) (state : BeaconState preset fork) : Prop :=
  ∀ (pq : .pq ≤ fork) (indices : List ValidatorIndex),
    store.getForkChoiceIndices config state pq = .ok indices → ∀ v ∈ indices, ∀ validator,
      state.validators.data[v.toNat]? = some validator →
        isAttestingAtFork state v validator (getCurrentEpoch state) = true

variable {store}

/-- Before PQ no voter of fork choice is read, so the premise holds. -/
theorem ForkChoiceVotersAttest.of_lt {config : Config} (before : fork < .pq)
    (state : BeaconState preset fork) : store.ForkChoiceVotersAttest config state :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- A read of the voters is the unslashed list of the state, by activity before PQ and by the
indices of `getForkChoiceIndices` from PQ. -/
theorem forkChoiceBalances_ok_cases {config : Config} {state : BeaconState preset fork}
    {balances : List (ValidatorIndex × Gwei)}
    (read : store.forkChoiceBalances config state = .ok balances) :
    (¬ Fork.pq ≤ fork ∧ balances = unslashedBalancesOf state none) ∨
      ∃ (pq : .pq ≤ fork) (indices : List ValidatorIndex),
        store.getForkChoiceIndices config state pq = .ok indices ∧
          balances = unslashedBalancesOf state (some indices) := by
  unfold forkChoiceBalances at read
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceDIte, bind, Except.bind] at read
    cases indicesOk : store.getForkChoiceIndices config state pq with
    | error e => simp [indicesOk] at read
    | ok indices =>
      simp only [indicesOk, pure, Except.pure, Except.ok.injEq] at read
      exact .inr ⟨pq, indices, indicesOk, read.symm⟩
  · simp only [pq, ↓reduceDIte, unslashedActiveBalances, ↓reduceIte, bind, Except.bind, pure,
      Except.pure, Except.mapError, Except.ok.injEq] at read
    exact .inl ⟨pq, read.symm⟩

/-- An index of the unslashed list of a state names a validator there that is not slashed.

It is counted: by a voter list, a member of it, and without one, active in the epoch. -/
private theorem mem_unslashedBalancesOf {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) {voters : Option (List ValidatorIndex)}
    {v : ValidatorIndex} (member : v ∈ (unslashedBalancesOf state voters).map (·.1)) :
    ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      validator.slashed = false ∧
      (match voters with
        | some indices => v ∈ indices
        | none => isActiveValidator validator (getCurrentEpoch state) = true) := by
  simp only [List.mem_map, unslashedBalancesOf, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at member
  obtain ⟨_, _, ⟨validator, position, inZip, flags, same⟩, rfl⟩ := member
  cases same
  have found := List.mem_zipIdx_iff_getElem?.mp inZip
  have lt : position < state.validators.data.size := by
    simpa using (List.getElem?_eq_some_iff.mp found).1
  have small : position < 2 ^ 64 := by
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    have bound : state.validators.data.size ≤ _ := within
    omega
  have back : position.toUInt64.toNat = position := toNat_toUInt64_of_lt within lt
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

The balances are the voters that `forkChoiceBalances` reads, at every fork. A validator weighs its
effective balance in the state, and the registry must stay within the limit of the preset. -/
theorem stake_supportersOf_eq_sum {config : Config} {node : ForkChoiceNode}
    {state : BeaconState preset fork} {balances : List (ValidatorIndex × Gwei)}
    (within : state.RegistryWithinLimit)
    (read : store.forkChoiceBalances config state = .ok balances) :
    stake (fun v => balanceAt state v.toNat) (store.supportersOf config state node) =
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
    simp only [entries, unslashedBalancesOf, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at member
    obtain ⟨validator, i, inZip, -, rfl, rfl⟩ := member
    have found := (List.mem_zipIdx_iff_getElem?.mp inZip)
    have lt : i < state.validators.data.size := by
      simpa using (List.getElem?_eq_some_iff.mp found).1
    rw [toNat_toUInt64_of_lt within lt]
    simp [balanceAt, by simpa using found]
  -- The positions are distinct, since each is below the limit of the registry.
  have distinct : (entries.map (·.1)).Nodup := by
    have base : state.validators.data.toList.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
      have := List.pairwise_lt_range' (s := 0) (n := state.validators.data.toList.length)
      rw [← List.zipIdx_map_snd 0] at this
      exact List.pairwise_map.mp this
    have fits : ∀ entry ∈ state.validators.data.toList.zipIdx, entry.2 < 2 ^ 64 := by
      intro entry member
      have inside : entry.2 < state.validators.data.size := by
        simpa using (List.mem_zipIdx' member).1
      have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
      have bound : state.validators.data.size ≤ _ := within
      omega
    simp only [entries, unslashedBalancesOf, List.map_filterMap]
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

The registry of the state must stay within the limit of the preset. -/
theorem stake_supportersOf {config : Config} {node : ForkChoiceNode}
    {state : BeaconState preset fork} {score : Gwei} (within : state.RegistryWithinLimit)
    (computed : store.getAttestationScore config node state = .ok score) :
    stake (fun v => balanceAt state v.toNat) (store.supportersOf config state node) =
      score.toNat := by
  -- A computed score read the voters, and its votes sum over them.
  obtain ⟨balances, read⟩ := store.forkChoiceBalances_ok_of_getAttestationScore computed
  rw [stake_supportersOf_eq_sum within read, store.getAttestationScore_toNat_eq_sum read computed]

/-- A supporter is an index of the voters that `forkChoiceBalances` reads. -/
private theorem mem_supportersOf {config : Config} {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex}
    (member : v ∈ store.supportersOf config state node) :
    ∃ balances, store.forkChoiceBalances config state = .ok balances ∧
      v ∈ balances.map (·.1) ∧ store.voteCountsFor node v = true := by
  unfold supportersOf at member
  split at member
  · rename_i balances read
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at member
    obtain ⟨⟨index, gwei⟩, ⟨inside, counts⟩, rfl⟩ := member
    exact ⟨balances, read, List.mem_map.mpr ⟨_, inside, rfl⟩, counts⟩
  · simp at member

/-- The vote of each supporter of a node counts for that node. -/
theorem voteCountsFor_of_mem_supportersOf {config : Config} {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex}
    (member : v ∈ store.supportersOf config state node) :
    store.voteCountsFor node v = true := by
  obtain ⟨-, -, -, counts⟩ := mem_supportersOf member
  exact counts

/-- A supporter is held by the state that it counts in, and counts in its active stake.

Before PQ it is active there. From PQ it attests there, by the premise that the voters of fork
choice attest in the state's epoch.

The registry of the state must stay within the limit of the preset. -/
theorem attesting_of_mem_supportersOf {config : Config} {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex} (within : state.RegistryWithinLimit)
    (votersAttest : store.ForkChoiceVotersAttest config state)
    (member : v ∈ store.supportersOf config state node) :
    ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      isAttestingAtFork state v validator (getCurrentEpoch state) = true := by
  obtain ⟨balances, read, listed, -⟩ := mem_supportersOf member
  rcases forkChoiceBalances_ok_cases read with ⟨notPq, rfl⟩ | ⟨pq, indices, indicesOk, rfl⟩
  · obtain ⟨validator, found, -, active⟩ := mem_unslashedBalancesOf within listed
    exact ⟨validator, found, by simpa [isAttestingAtFork, notPq] using active⟩
  · obtain ⟨validator, found, -, voter⟩ := mem_unslashedBalancesOf within listed
    exact ⟨validator, found, votersAttest pq indices indicesOk v voter validator found⟩

/-- A supporter is active in the state that it counts in.

The registry of the state must stay within the limit of the preset.

From PQ each member of an attesting set must be active at its epoch, and the voters of fork choice
must attest in the state's epoch. -/
theorem isActiveAt_of_mem_supportersOf {config : Config} {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex} (within : state.RegistryWithinLimit)
    (activeSets : AttestingSetsActive state)
    (votersAttest : store.ForkChoiceVotersAttest config state)
    (member : v ∈ store.supportersOf config state node) :
    isActiveAt state (getCurrentEpoch state) v.toNat = true := by
  obtain ⟨validator, found, active⟩ := attesting_of_mem_supportersOf within votersAttest member
  simp [isActiveAt, found, isActiveValidator_of_isAttestingAtFork activeSets found active]

end Store

end EthLib.Consensus
