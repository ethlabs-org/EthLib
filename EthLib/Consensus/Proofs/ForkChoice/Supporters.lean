module

public import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
public import EthLib.Consensus.Proofs.Transition.FfgStake

/-!
# Proofs: the supporters of a node and their stake

The supporters of a node are the validators that count in a state and whose vote counts for it.

They are active and not slashed in that state.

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

They are active and not slashed in that state, and their latest vote counts for the node. -/
def supportersOf (state : BeaconState preset fork) (node : ForkChoiceNode) :
    Finset ValidatorIndex :=
  (((unslashedActiveList state).filter (store.voteCountsFor node ·.1)).map (·.1)).toFinset

variable {store}

/-- The stake of the supporters of a node is the sum of the balances whose vote counts for it.

A validator weighs its effective balance in the state.

The registry of the state must stay within the limit of the preset. -/
theorem stake_supportersOf_eq_sum {node : ForkChoiceNode} {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) :
    stake (fun v => balanceAt state v.toNat) (store.supportersOf state node) =
      ((unslashedActiveList state).map fun entry =>
        if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum := by
  set entries := unslashedActiveList state
  -- Each entry is a position of the registry with its effective balance.
  have balance : ∀ entry ∈ entries, balanceAt state entry.1.toNat = entry.2.toNat := by
    rintro ⟨index, gwei⟩ member
    simp only [entries, unslashedActiveList, List.mem_filterMap, Option.ite_none_right_eq_some,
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
    simp only [entries, unslashedActiveList, List.map_filterMap]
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
  rw [supportersOf, stake, List.sum_toFinset _ chosen, List.map_map]
  exact (congrArg List.sum (List.map_congr_left (g := fun entry => entry.2.toNat)
    fun entry member => balance entry (List.mem_of_mem_filter member))).trans
      (by simpa using (EthLib.Base.sum_map_ite_eq_sum_filter
        (fun entry => store.voteCountsFor node entry.1 = true) _ entries).symm)

/-- The votes that the store counts for a node are the stake of its supporters.

A validator weighs its effective balance in the state.

The registry of the state must stay within the limit of the preset. -/
theorem stake_supportersOf {node : ForkChoiceNode} {state : BeaconState preset fork}
    {score : Gwei} (within : state.RegistryWithinLimit)
    (computed : store.getAttestationScore node state = .ok score) :
    stake (fun v => balanceAt state v.toNat) (store.supportersOf state node) = score.toNat := by
  -- A computed score read the balances, and a successful read is the total list.
  obtain ⟨balances, read⟩ := store.unslashedActiveBalances_ok_of_getAttestationScore computed
  have listed := unslashedActiveBalances_eq_list read
  subst listed
  rw [stake_supportersOf_eq_sum within, store.getAttestationScore_toNat_eq_sum read computed]

/-- The vote of each supporter of a node counts for that node. -/
theorem voteCountsFor_of_mem_supportersOf {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex} (member : v ∈ store.supportersOf state node) :
    store.voteCountsFor node v = true := by
  simp only [supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at member
  obtain ⟨⟨index, gwei⟩, ⟨-, counts⟩, rfl⟩ := member
  exact counts

/-- A supporter is held by the state that it counts in, and counts in its active stake.

Before PQ it is active there, and from PQ it attests.

The registry of the state must stay within the limit of the preset. -/
theorem attesting_of_mem_supportersOf {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex} (within : state.RegistryWithinLimit)
    (member : v ∈ store.supportersOf state node) :
    ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      isAttestingAtFork state v validator (getCurrentEpoch state) = true := by
  simp only [supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at member
  obtain ⟨⟨index, gwei⟩, ⟨inside, -⟩, rfl⟩ := member
  obtain ⟨validator, found, attesting, -⟩ :=
    (mem_unslashedActiveBalances_iff within).mp (List.mem_map.mpr ⟨_, inside, rfl⟩)
  exact ⟨validator, found, attesting⟩

/-- A supporter is active in the state that it counts in.

The registry of the state must stay within the limit of the preset.

From PQ each member of an attesting set must be active at its epoch. -/
theorem isActiveAt_of_mem_supportersOf {state : BeaconState preset fork} {node : ForkChoiceNode}
    {v : ValidatorIndex} (within : state.RegistryWithinLimit)
    (activeSets : AttestingSetsActive state) (member : v ∈ store.supportersOf state node) :
    isActiveAt state (getCurrentEpoch state) v.toNat = true := by
  simp only [supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at member
  obtain ⟨⟨index, gwei⟩, ⟨inside, -⟩, rfl⟩ := member
  obtain ⟨validator, found, active, -⟩ :=
    (mem_unslashedActiveBalances_iff within).mp (List.mem_map.mpr ⟨_, inside, rfl⟩)
  simp [isActiveAt, found, isActiveValidator_of_isAttestingAtFork activeSets found active]

end Store

end EthLib.Consensus
