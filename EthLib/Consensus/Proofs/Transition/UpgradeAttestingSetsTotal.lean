module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Accessors
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Shuffle
import EthLib.Consensus.Proofs.ShufflePermutation

/-!
# Proofs: the attesting sets of the PQ upgrade are computed

`upgradeAttestingSets` writes the attesting sets of the upgrade epoch and the next.

Each set is computed when six conditions hold:

* the seeds of both epochs exist.
  That needs room for the epoch after the upgrade plus the history of mixes;
* `MIN_SEED_LOOKAHEAD` is less than `EPOCHS_PER_HISTORICAL_VECTOR`;
* the registry has at most `2^40` validators, the bound of the shuffle;
* every effective balance is at most `MAX_EFFECTIVE_BALANCE_IZAR`;
* a full core and a full orbit fit `ATTESTING_SET_LIMIT` (`AttestingSetFits`);
* the ring of attesting sets has a positive length.

None of them reads the builders, the payments or the balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config}

/-- A list of at most `ATTESTING_SET_LIMIT` indices is stored. -/
theorem toAttestingSetIndices_exists_ok {indices : List ValidatorIndex}
    (fits : indices.length ≤ preset.ATTESTING_SET_LIMIT.toNat) :
    ∃ stored, toAttestingSetIndices (preset := preset) indices = .ok stored := by
  unfold toAttestingSetIndices
  split
  · exact ⟨_, rfl⟩
  · rename_i over
    exact absurd (by simpa using fits) over

/-- The orbit is drawn when the seed exists and the pool and the rounds fit the shuffle.

It has at most `ORBIT_SIZE` validators. -/
theorem computeOrbitIndices_exists_ok {state : BeaconState preset .pq} {epoch : Epoch}
    {pool : List ValidatorIndex}
    (epochRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (small : pool.length ≤ 2 ^ 40) (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    ∃ orbit, computeOrbitIndices config state epoch pool = .ok orbit ∧
      orbit.length ≤ config.ORBIT_SIZE.toNat := by
  obtain ⟨seed, seedOk⟩ := getSeed_ok (state := state) DOMAIN_ORBIT epochRoom lookahead
  have lengthFits : pool.length < 2 ^ 64 := Nat.lt_of_le_of_lt small (by decide)
  have count := Uint64.toNat_toUInt64 lengthFits
  unfold computeOrbitIndices
  simp only [seedOk, liftArith, Uint64.ofNatChecked_of_lt lengthFits, Except.mapError, bind,
    Except.bind]
  split
  · -- No draw fails: each reads a position of the pool.
    rename_i e failed
    obtain ⟨i, member, bad⟩ := exists_mem_of_mapM_error failed
    have below : i < pool.length :=
      Nat.lt_of_lt_of_le (List.mem_range.mp member) (Nat.min_le_right _ _)
    have iFits : i < 2 ^ 64 := Nat.lt_trans below lengthFits
    have lt : i.toUInt64 < pool.length.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt, Uint64.toNat_toUInt64 iFits, count]
      exact below
    have position : Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed
        pool.length.toUInt64.toNat i.toUInt64.toNat < pool.length := by
      have := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
        (seed := seed) (UInt64.lt_iff_toNat_lt.mp lt)
      rw [count] at this ⊢
      exact this
    have read : (UInt64.ofNat (Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed
        pool.length.toUInt64.toNat i.toUInt64.toNat)).toNat < pool.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans position lengthFits)]
      exact position
    rw [computeShuffledIndex_eq lt (by rw [count]; exact .inr small) rounds] at bad
    dsimp only at bad
    rw [List.getElem?_eq_getElem read] at bad
    cases bad
  · rename_i drawn drawnOk
    refine ⟨drawn.mergeSort, by rw [Base.mergeSort_eq]; rfl, ?_⟩
    rw [List.length_mergeSort, mapM_ok_length drawnOk, List.length_range]
    exact Nat.min_le_left _ _

/-- A bind in `Except` succeeds when its first step does and every continuation does. -/
private theorem exists_ok_bind' {α β ε : Type} {x : Except ε α} {g : α → Except ε β}
    (first : ∃ a, x = .ok a) (rest : ∀ a, ∃ b, g a = .ok b) : ∃ b, (x >>= g) = .ok b := by
  obtain ⟨a, rfl⟩ := first
  exact rest a

/-- Let a core and a full orbit fit, the candidates and rounds fit the shuffle, and the seed exist.

Then the attesting set of the core is computed. -/
theorem computeAttestingSet_exists_ok {state : BeaconState preset .pq} {epoch : Epoch}
    {core candidates : List ValidatorIndex}
    -- The epoch plus the length of the history of mixes fits in 64 bits.
    (epochRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The shortest seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- There are at most `2 ^ 40` candidates, and the shuffle has at most 256 rounds.
    (small : candidates.length ≤ 2 ^ 40) (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The core fits `ATTESTING_SET_LIMIT`.
    (coreFits : core.length ≤ preset.ATTESTING_SET_LIMIT.toNat)
    -- The size of an orbit fits `ATTESTING_SET_LIMIT`.
    (orbitFits : config.ORBIT_SIZE.toNat ≤ preset.ATTESTING_SET_LIMIT.toNat) :
    -- Computing the attesting set of the epoch succeeds.
    ∃ attestingSet, computeAttestingSet config state epoch core candidates = .ok attestingSet := by
  have poolSmall : (candidates.filter (!core.contains ·)).length ≤ 2 ^ 40 :=
    Nat.le_trans (List.length_filter_le _ _) small
  obtain ⟨orbit, orbitOk, orbitLength⟩ :=
    computeOrbitIndices_exists_ok (config := config) (state := state) epochRoom lookahead poolSmall
      rounds
  obtain ⟨storedCore, coreOk⟩ := toAttestingSetIndices_exists_ok (preset := preset) coreFits
  obtain ⟨storedOrbit, storedOrbitOk⟩ :=
    toAttestingSetIndices_exists_ok (preset := preset) (Nat.le_trans orbitLength orbitFits)
  have countFits : (candidates.filter (!core.contains ·)).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt poolSmall (by decide)
  unfold computeAttestingSet
  simp only [orbitOk, coreOk, storedOrbitOk, liftArith, Uint64.ofNatChecked_of_lt countFits,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- The candidates of an epoch are positions of the registry, as many as validators at most. -/
theorem getAttestingCandidates_exists_ok {state : BeaconState preset .pq} {epoch : Epoch}
    (room : state.validators.data.size ≤ 2 ^ 64) :
    ∃ candidates, getAttestingCandidates state epoch = .ok candidates ∧
      candidates.length ≤ state.validators.data.size ∧
      ∀ index ∈ candidates, index.toNat < state.validators.data.size := by
  let positions := state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isActiveValidator validator epoch && !validator.slashed then some index else none
  have inside : ∀ p ∈ positions, p < state.validators.data.size := by
    intro p member
    obtain ⟨⟨v, q⟩, listed, chosen⟩ := List.mem_filterMap.mp member
    dsimp only at chosen
    split at chosen
    · cases chosen
      have := List.mem_zipIdx listed
      simp at this
      exact this.1
    · cases chosen
  have converted : positions.mapM Uint64.ofNatChecked = .ok (positions.map Nat.toUInt64) :=
    mapM_eq_ok_map fun p member =>
      Uint64.ofNatChecked_of_lt (Nat.lt_of_lt_of_le (inside p member) room)
  refine ⟨positions.map Nat.toUInt64, ?_, ?_, ?_⟩
  · simp only [getAttestingCandidates, liftArith]
    show (positions.mapM Uint64.ofNatChecked).mapError _ = _
    rw [converted]
    rfl
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  · intro index member
    obtain ⟨p, listed, rfl⟩ := List.mem_map.mp member
    rw [Uint64.toNat_toUInt64 (Nat.lt_of_lt_of_le (inside p listed) room)]
    exact inside p listed

/-- Ring `get_core_entrants` at a8b0e5ed6 ranks only non-exiting candidates outside the core. -/
theorem getCoreEntrants_exists_ok {state : BeaconState preset .pq}
    {core candidates : List ValidatorIndex} {epoch : Epoch} {seed : Bytes32}
    (inside : ∀ index ∈ candidates, index.toNat < state.validators.data.size)
    (seedOk : getSeed state epoch DOMAIN_ORBIT = .ok seed)
    (cap : ∀ i ∈ candidates, i ∉ core → ∀ v, getValidator state i = .ok v →
      v.exitEpoch = FAR_FUTURE_EPOCH → v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∃ entrants, getCoreEntrants state epoch core candidates = .ok entrants := by
  unfold getCoreEntrants
  obtain ⟨found, foundOk⟩ := filterMapM_ok_of_forall (l := candidates)
    (f := fun index : ValidatorIndex => (do
      if core.contains index then return none
      let validator ← getValidator state index
      if validator.exitEpoch != FAR_FUTURE_EPOCH then return none
      return some (← coreRank state epoch index validator.effectiveBalance) :
        Except AccessorError (Option (Gwei × Nat × ValidatorIndex)))) fun index member => by
    by_cases held : index ∈ core
    · simp [held, pure, Except.pure]
    · let v := state.validators.data[index.toNat]'(inside index member)
      have read : getValidator state index = .ok v := by
        simp [getValidator, Array.getElem?_eq_getElem (inside index member), v]
      by_cases eligible : v.exitEpoch = FAR_FUTURE_EPOCH
      · simp [held, read, eligible, coreRank, seedOk, liftArith, Uint64.subChecked,
          cap index member held v read eligible, bind, Except.bind, pure, Except.pure,
          Except.mapError]
      · simp [held, read, eligible, bind, Except.bind, pure, Except.pure]
  exact ⟨_, by rw [foundOk]; rfl⟩

/-- The rank of a validator of the registry is read when the seed is.

Its effective balance must be within the PQ cap. -/
theorem getCoreRank_exists_ok {fork : Fork} {state : BeaconState preset fork} {epoch : Epoch}
    {seed : Bytes32} (seedOk : getSeed state epoch DOMAIN_ORBIT = .ok seed)
    (cap : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {index : ValidatorIndex} (inside : index.toNat < state.validators.data.size) :
    ∃ rank, getCoreRank state epoch index = .ok rank := by
  have fits := cap state.validators.data[index.toNat] (Array.getElem_mem inside)
  simp [getCoreRank, effectiveBalanceAt, getValidator, Array.getElem?_eq_getElem inside,
    coreRank, seedOk, liftArith, Uint64.subChecked, fits, Except.mapError, bind, Except.bind,
    pure, Except.pure]

/-- Validators of the registry are sorted by rank when the seed is read.

Their effective balances must be within the PQ cap. -/
theorem sortByCoreRank_exists_ok {fork : Fork} {state : BeaconState preset fork} {epoch : Epoch}
    {seed : Bytes32} (seedOk : getSeed state epoch DOMAIN_ORBIT = .ok seed)
    (cap : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {indices : List ValidatorIndex}
    (inside : ∀ index ∈ indices, index.toNat < state.validators.data.size) :
    ∃ sorted, sortByCoreRank state epoch indices = .ok sorted := by
  obtain ⟨ranked, rankedOk⟩ := mapM_exists_ok (xs := indices) (f := getCoreRank state epoch)
    fun index member => getCoreRank_exists_ok seedOk cap (inside index member)
  exact ⟨_, by unfold sortByCoreRank; rw [rankedOk]; rfl⟩

/-- The candidates that are not exiting are read for validators of the registry. -/
theorem nonExiting_exists_ok {fork : Fork} {state : BeaconState preset fork}
    {candidates : List ValidatorIndex}
    (inside : ∀ index ∈ candidates, index.toNat < state.validators.data.size) :
    ∃ nonExiting, candidates.filterMapM (fun index => do
      return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index
        else none : ValidatorIndex → Except AccessorError (Option ValidatorIndex)) =
      .ok nonExiting :=
  filterMapM_ok_of_forall fun index member =>
    ⟨if (state.validators.data[index.toNat]'(inside index member)).exitEpoch == FAR_FUTURE_EPOCH
      then some index else none,
      by simp [getValidator, Array.getElem?_eq_getElem (inside index member), bind, Except.bind,
        pure, Except.pure]⟩

/-- The upgrade core is ranked when the seed of the upgrade epoch exists.

Each effective balance must be within the PQ cap. -/
theorem computeUpgradeCore_exists_ok {post : BeaconState preset .pq}
    (rankRoom : (getCurrentEpoch post).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (cap : ∀ v ∈ post.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (few : post.validators.data.size ≤ 2 ^ 40) :
    ∃ upgradeCore, computeUpgradeCore config post = .ok upgradeCore := by
  obtain ⟨candidates, candidatesOk, _, inside⟩ :=
    getAttestingCandidates_exists_ok (state := post) (epoch := getCurrentEpoch post)
      (Nat.le_trans few (by decide))
  obtain ⟨_, seedOk⟩ := getSeed_ok (state := post) DOMAIN_ORBIT rankRoom lookahead
  obtain ⟨eligible, eligibleOk⟩ := nonExiting_exists_ok inside
  obtain ⟨sorted, sortedOk⟩ := sortByCoreRank_exists_ok seedOk cap
    fun index member => inside index ((nonExiting_sublist eligibleOk).subset member)
  refine ⟨sorted.take config.CORE_SIZE.toNat, ?_⟩
  unfold computeUpgradeCore
  dsimp only
  rw [candidatesOk, ok_bind, eligibleOk, ok_bind, sortedOk]
  rfl

/-- Let the seed exist, and the registry and the rounds fit the shuffle.

Let a full core and orbit fit their lists.

Let every effective balance be at most `MAX_EFFECTIVE_BALANCE_IZAR` too.

Then the upgrade's attesting set of an epoch is computed. -/
theorem computeUpgradeAttestingSet_exists_ok {post : BeaconState preset .pq} {epoch : Epoch}
    -- The epoch plus the length of the history of mixes fits in 64 bits.
    (epochRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The current epoch plus that length fits in 64 bits.
    (rankRoom : (getCurrentEpoch post).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Each effective balance is at most `MAX_EFFECTIVE_BALANCE_IZAR`.
    (cap : ∀ v ∈ post.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The shortest seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- There are at most `2 ^ 40` validators, and the shuffle has at most 256 rounds.
    (few : post.validators.data.size ≤ 2 ^ 40) (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- A full core and a full orbit fit `ATTESTING_SET_LIMIT`.
    (fits : AttestingSetFits preset config) :
    -- Computing the upgrade's attesting set of the epoch succeeds.
    ∃ attestingSet, computeUpgradeAttestingSet config post epoch = .ok attestingSet := by
  obtain ⟨upgradeCore, coreOk⟩ :=
    computeUpgradeCore_exists_ok (config := config) rankRoom cap lookahead few
  obtain ⟨candidates, candidatesOk, length, _⟩ :=
    getAttestingCandidates_exists_ok (state := post) (epoch := epoch)
      (Nat.le_trans few (by decide))
  let core := upgradeCore.filter (candidates.contains ·)
  have coreFits : core.length ≤ preset.ATTESTING_SET_LIMIT.toNat := by
    have filtered := List.length_filter_le (l := upgradeCore) (p := (candidates.contains ·))
    have := (computeUpgradeCore_spec coreOk).1
    unfold AttestingSetFits at fits
    change core.length ≤ _ at filtered
    omega
  obtain ⟨attestingSet, setOk⟩ := computeAttestingSet_exists_ok (config := config) (state := post)
    (epoch := epoch) (candidates := candidates) epochRoom lookahead (Nat.le_trans length few)
    rounds coreFits (by unfold AttestingSetFits at fits; omega)
  refine ⟨attestingSet, ?_⟩
  unfold computeUpgradeAttestingSet
  simp only [coreOk, candidatesOk, bind, Except.bind]
  exact setOk

/-- Let the attesting set of an epoch be computed, and the ring have a positive length.

Then the upgrade writes that set. -/
theorem writeUpgradeAttestingSet_exists_ok {post : BeaconState preset .pq} {epoch : Epoch}
    -- The epoch plus the length of the history of mixes fits in 64 bits.
    (epochRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The current epoch plus that length fits in 64 bits.
    (rankRoom : (getCurrentEpoch post).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Each effective balance is at most `MAX_EFFECTIVE_BALANCE_IZAR`.
    (cap : ∀ v ∈ post.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The shortest seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- There are at most `2 ^ 40` validators, and the shuffle has at most 256 rounds.
    (few : post.validators.data.size ≤ 2 ^ 40) (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- A full core and a full orbit fit `ATTESTING_SET_LIMIT`.
    (fits : AttestingSetFits preset config)
    -- The ring of attesting sets has at least one slot.
    (ring : preset.ATTESTING_SET_EPOCHS ≠ 0) :
    -- Writing the upgrade's attesting set of the epoch succeeds.
    ∃ written, writeUpgradeAttestingSet config post epoch = .ok written := by
  obtain ⟨attestingSet, setOk⟩ :=
    computeUpgradeAttestingSet_exists_ok (config := config) epochRoom rankRoom cap lookahead few
      rounds fits
  unfold writeUpgradeAttestingSet
  simp only [setOk, writeCircular, ring, ↓reduceDIte, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- After genesis the upgrade writes the empty set of the epoch before it (spec 48c8fb1c7).

At genesis it returns the state unchanged.

On a nonempty ring the step succeeds in both cases, and keeps the slot and the registry. -/
theorem writeUpgradePreviousSet_exists_ok {post : BeaconState preset .pq}
    (ring : preset.ATTESTING_SET_EPOCHS ≠ 0) :
    ∃ mid, writeUpgradePreviousSet post = .ok mid ∧ mid.slot = post.slot ∧
      mid.validators = post.validators := by
  unfold writeUpgradePreviousSet
  dsimp only
  split
  · simp only [writeCircular_of_ne_zero _ _ _ ring, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl⟩

/-- The upgrade writes the attesting sets of its epoch and the next.

The seed of the next epoch needs room for that epoch plus the history of mixes. -/
theorem upgradeAttestingSets_exists_ok {post : BeaconState preset .pq}
    -- The next epoch plus the length of the history of mixes fits in 64 bits.
    (nextRoom : (getCurrentEpoch post).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat <
      2 ^ 64)
    -- The shortest seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- There are at most `2 ^ 40` validators, and the shuffle has at most 256 rounds.
    (few : post.validators.data.size ≤ 2 ^ 40) (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- A full core and a full orbit fit `ATTESTING_SET_LIMIT`.
    (fits : AttestingSetFits preset config)
    -- Each effective balance is at most `MAX_EFFECTIVE_BALANCE_IZAR`.
    (cap : ∀ v ∈ post.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring of attesting sets has at least one slot.
    (ring : preset.ATTESTING_SET_EPOCHS ≠ 0) :
    -- The upgrade of the attesting sets succeeds.
    ∃ written, upgradeAttestingSets config post = .ok written := by
  have nextFits : (getCurrentEpoch post).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    simp only [UInt64.toNat_one]; omega
  obtain ⟨mid, midOk, midSlot, midValidators⟩ :=
    writeUpgradePreviousSet_exists_ok (post := post) ring
  have midEpoch : getCurrentEpoch mid = getCurrentEpoch post := by simp [getCurrentEpoch, midSlot]
  have rankRoom :
      (getCurrentEpoch mid).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
    rw [midEpoch]
    omega
  obtain ⟨first, firstOk⟩ := writeUpgradeAttestingSet_exists_ok (config := config)
    (post := mid) (epoch := getCurrentEpoch post) (by omega) rankRoom
    (by rw [midValidators]; exact cap) lookahead
    (by rw [midValidators]; exact few) rounds fits ring
  have frame := writeUpgradeAttestingSet_frame firstOk
  have next : (getCurrentEpoch post + 1).toNat = (getCurrentEpoch post).toNat + 1 := by
    have := Uint64.toNat_add_of_lt nextFits
    simpa using this
  obtain ⟨second, secondOk⟩ := writeUpgradeAttestingSet_exists_ok (config := config)
    (post := first) (epoch := getCurrentEpoch post + 1) (by rw [next]; exact nextRoom)
    (by rw [frame]; exact rankRoom)
    (by rw [frame, midValidators]; exact cap) lookahead
    (by rw [frame, midValidators]; exact few) rounds fits ring
  refine ⟨second, ?_⟩
  rw [upgradeAttestingSets_eq (by omega)]
  simp only [midOk, liftArith, Uint64.addChecked_of_lt nextFits, Except.mapError, bind,
    Except.bind, List.foldlM_cons, firstOk, secondOk, List.foldlM_nil, pure, Except.pure]

end EthLib.Consensus
