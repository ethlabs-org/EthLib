module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainHolds

/-!
# Proofs: from Gloas, the states of a chain are sized

`ChainHolds.sized_of_gloas` proves `SszType.Sized` for a state of a chain, from its run bounds.

At Heze it also takes a bound on the builder registrations, which no fact of a chain counts.
-/

-- From Gloas, EIP-7688 makes the registries, the queues and their companions progressive lists.
--
-- Their types set no limit.
--
-- A root mixes in the count of each one as a 256-bit word, so `Sized` asks each below `2^256`.

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A progressive list of elements with bounded counts is sized when its count fits the word. -/
theorem commitmentSized_progressiveList {element : Desc} {limit : Option Nat}
    {values : List Value} (fitted : Fits (.progressiveList element limit) (.seq values))
    (count : values.length < 2 ^ 256) (bounded : element.countsBounded = true) :
    CommitmentSized (.progressiveList element limit) (.seq values) := by
  cases fitted with
  | progressiveList _ each =>
    exact .progressiveList count fun value member =>
      commitmentSized_of_countsBounded bounded (each value member)

/-- **From Gloas, a state whose progressive lists count below `2^256` is sized.**

Ten of them are there from Gloas on, and Heze holds two lists of registrations besides.

The other fields have types that bound their counts. -/
theorem BeaconState.sized_of_counts [LawfulSszProjection (BeaconState preset fork)]
    -- A state at Gloas or later.
    {state : BeaconState preset fork} (gloas : .glamsterdam ≤ fork)
    -- Each of the ten progressive lists from Gloas on has fewer than 2^256 elements.
    (counts : state.validators.data.size < 2 ^ 256 ∧ state.balances.data.size < 2 ^ 256 ∧
      (state.previousEpochParticipation (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 256 ∧
      (state.currentEpochParticipation (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 256 ∧
      (state.inactivityScores (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 256 ∧
      (state.pendingDeposits (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 256 ∧
      (state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 256 ∧
      (state.pendingConsolidations (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 256 ∧
      (state.builders gloas).data.size < 2 ^ 256 ∧
      (state.builderPendingWithdrawals gloas).data.size < 2 ^ 256)
    -- From Heze and before Izar, each list of registrations has fewer than 2^256 elements.
    (registrations : ∀ heze : .hegota ≤ fork ∧ fork < .izar,
      (state.validatorPqRegistrations heze).data.size < 2 ^ 256 ∧
        (state.builderPqRegistrations heze).data.size < 2 ^ 256) :
    -- Then the state is sized.
    SszType.Sized state := by
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
  have bellatrix : Fork.bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) gloas
  have fulu : Fork.fusaka ≤ fork := Nat.le_trans (by decide) gloas
  have n1 : ¬fork < Fork.altair := Nat.not_lt_of_le altair
  have n6 : ¬fork < Fork.glamsterdam := Nat.not_lt_of_le gloas
  have bound : ∀ x : UInt64, x.toNat <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
    fun x => Nat.lt_of_lt_of_le (UInt64.toNat_lt x) (by decide)
  -- Before Heze the votes on the execution chain are limited by a product of two such values.
  have product : ∀ x y : UInt64, x.toNat * y.toNat <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
    fun x y => Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_lt (UInt64.toNat_lt x) (UInt64.toNat_lt y)) (by decide)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := counts
  -- The state is a progressive container: each field is sized, by its type or by its count.
  have fit := LawfulSszProjection.fits state
  unfold SszType.Sized SszType.desc SszType.toValue BeaconState.instSszType
    SszType.forkContainer at fit ⊢
  simp only [gloas, ↓reduceIte, SszType.progressiveContainer] at fit ⊢
  cases fit with
  | progressiveContainer _ each =>
    refine .progressiveContainer fun pair member => ?_
    by_cases bounded : pair.1.countsBounded = true
    · exact commitmentSized_of_countsBounded bounded (each pair member)
    · have fitted := each pair member
      have before7 : (fork < Fork.hegota) = ¬Fork.hegota ≤ fork := propext Nat.not_le.symm
      have before9 : (fork < Fork.izar) = ¬Fork.izar ≤ fork := propext Nat.not_le.symm
      -- The fields that a state holds change at Heze, at Izar and at the tag of the direct upgrade.
      by_cases heze : Fork.hegota ≤ fork <;> by_cases izar : Fork.izar ≤ fork <;>
        by_cases pq : Fork.pq ≤ fork
      any_goals exact absurd (Nat.le_trans (by decide) izar) heze
      any_goals exact absurd (Nat.le_trans (by decide) pq) izar
      all_goals
        simp only [SszFields.descs, SszFields.toValues, gloas, heze, izar, pq, altair, bellatrix,
          capella, electra, fulu, n1, n6, before7, before9, and_false, and_true, not_true_eq_false,
          not_false_eq_true, ↓reduceIte, ↓reduceDIte, List.zip_cons_cons, List.zip_nil_right,
          List.mem_cons, List.not_mem_nil, or_false] at member
        repeat' rcases member with rfl | member
      -- A field whose type bounds its counts contradicts `bounded`; the rest are the lists.
      all_goals first
        | (exfalso; apply bounded; dsimp only
           first
           | decide
           | (simp [SszType.desc, Desc.countsBounded, Desc.allCountsBounded, SszFields.descs,
              Desc.uint64, bound, product, gloas]; done))
        | (dsimp only at fitted ⊢
           simp only [SszType.desc, SszType.toValue, gloas, ↓reduceIte] at fitted ⊢
           refine commitmentSized_progressiveList fitted ?_ ?_
           · first
             | simpa using ‹_ < 2 ^ 256›
             | simpa using (registrations ⟨heze, Nat.lt_of_not_le izar⟩).1
             | simpa using (registrations ⟨heze, Nat.lt_of_not_le izar⟩).2
           · first
             | decide
             | (rw [Validator.sszAt, ite_eq_left izar]; decide)
             | (rw [Validator.sszAt, ite_eq_right izar]; decide)
             | (rw [Builder.sszAt, ite_eq_left izar]; decide)
             | (rw [Builder.sszAt, ite_eq_right izar]; decide))

/-- **From Gloas, a state of a chain is sized.**

The facts of the chain bound each progressive list but one.

At Heze that one is the list of builder registrations, so its count is a premise. -/
theorem ChainHolds.sized_of_gloas [LawfulSszProjection (BeaconState preset fork)] {start : RunStart}
    {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {state : BeaconState preset fork}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- The current epoch is within the epochs of the chain.
    (counted : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    -- The state is at Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- From Heze and before Izar, the builder registrations number fewer than 2^256.
    (registered : ∀ heze : .hegota ≤ fork ∧ fork < .izar,
      (state.builderPqRegistrations heze).data.size < 2 ^ 256) :
    -- Then the state is sized.
    SszType.Sized state := by
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) gloas
  -- The counts of the ten progressive lists.
  --
  -- The registry has at most `2^64` validators.
  --
  -- The balances, the flags and the scores have one entry for each validator.
  --
  -- The pending deposits are within the registry load, at most `2^40` on the chain.
  --
  -- The pending partial withdrawals and consolidations are within their `UInt64` limits.
  --
  -- The builders and their pending withdrawals are within their run bounds.
  --
  -- Those bounds are sums and products of `UInt64` values and the load.
  have wide : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have run := holds.bounded
  have load := (holds.run conditions counted).load.2.2
  have registry : state.validators.data.size ≤ 2 ^ 64 := holds.invariant.registryIndexable
  have balances := holds.invariant.balancesMatch
  have participation := holds.shaped.participationMatches altair
  have scores := holds.shaped.inactivityScoresMatch altair
  have deposits : (state.pendingDeposits electra).data.size ≤ 2 ^ 40 := by
    have weighted := run.load
    have := one_le_registryLoadFactor fork
    have := Nat.le_mul_of_pos_left (registryLoad state) (show 0 < registryLoadFactor fork by omega)
    unfold registryLoad at *
    simp only [electra, ↓reduceDIte] at *
    omega
  have partials := run.partialWithdrawals electra
  have consolidations := run.consolidationQueue electra
  have epoch := UInt64.toNat_lt (getCurrentEpoch state)
  have slotLt := UInt64.toNat_lt state.latestBlockHeader.slot
  have spe := UInt64.toNat_lt preset.SLOTS_PER_EPOCH
  have builders := run.builders gloas
  have withdrawals := run.builderWithdrawals gloas
  have elapsed : (getCurrentEpoch state).toNat - startEpoch < 2 ^ 64 := by omega
  have released := Nat.mul_lt_mul_of_lt_of_lt elapsed spe
  have requested := Nat.mul_le_mul (Nat.le_of_lt (UInt64.toNat_lt
    preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD)) (show state.latestBlockHeader.slot.toNat + 1 ≤
      2 ^ 64 by omega)
  have startWithdrawals := UInt64.toNat_lt (start.afterChain step blocks
    ((getCurrentEpoch state).toNat - startEpoch)).builderWithdrawals
  have startBuilders := UInt64.toNat_lt (start.afterChain step blocks
    ((getCurrentEpoch state).toNat - startEpoch)).builders
  have afterIzar : (if .izar ≤ fork then 2 * preset.SLOTS_PER_EPOCH.toNat else 0) ≤
      2 * preset.SLOTS_PER_EPOCH.toNat := by split <;> omega
  have counts : state.validators.data.size < 2 ^ 256 ∧ state.balances.data.size < 2 ^ 256 ∧
      (state.previousEpochParticipation altair).data.size < 2 ^ 256 ∧
      (state.currentEpochParticipation altair).data.size < 2 ^ 256 ∧
      (state.inactivityScores altair).data.size < 2 ^ 256 ∧
      (state.pendingDeposits electra).data.size < 2 ^ 256 ∧
      (state.pendingPartialWithdrawals electra).data.size < 2 ^ 256 ∧
      (state.pendingConsolidations electra).data.size < 2 ^ 256 ∧
      (state.builders gloas).data.size < 2 ^ 256 ∧
      (state.builderPendingWithdrawals gloas).data.size < 2 ^ 256 := by
    have := UInt64.toNat_lt preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT
    have := UInt64.toNat_lt preset.PENDING_CONSOLIDATIONS_LIMIT
    unfold BeaconState.RegistryIndexable BalancesMatch at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine BeaconState.sized_of_counts gloas counts fun heze => ⟨?_, registered heze⟩
  -- Each validator index owns at most one registration, and an index is a 64-bit value.
  have owners := (holds.registrations heze.1 heze.2).ownersDistinct
  have few := (owners.map fun _ _ => UInt64.toNat_inj.mp).length_le_of_subset
    (l₂ := List.range (2 ^ 64)) fun index member => by
      obtain ⟨owner, -, rfl⟩ := List.mem_map.mp member
      exact List.mem_range.mpr (UInt64.toNat_lt owner)
  simp only [List.length_map, Array.length_toList, List.length_range] at few
  omega

end EthLib.Consensus
