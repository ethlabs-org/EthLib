module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.Transition.UpgradeAttestingSetsTotal
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.Totality.Inactivity
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitRewards
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Base.Proofs.Except

/-!
# Proofs: the attesting-set update of a PQ epoch succeeds

From PQ the epoch writes the attesting set of `w = c + MIN_SEED_LOOKAHEAD + 1`.

Here `c` is the current epoch (`processAttestingSetUpdate`).

It reads the core of `w - 1` and keeps the members that are still active.

It admits entrants within the entry budget, and draws the orbit.

`processAttestingSetUpdate_exists_ok` shows that each read succeeds and no sum overflows:

* the ring window holds the set of `w - 1 = c + 1` (`RingWindow`, `RingHolds`);
* that set's members are registered (`AttestingSetsInRange`), so each read of a validator succeeds;
* the finalized epoch is at most the previous one, so the leak test succeeds;
* the entry budget fits 64 bits (`coreRoom`).
  It is the old `coreEntryBalance` plus the core entry churn (pq-orbit 5f07d0fe8);
* three times the largest effective balance fits 64 bits (`costRoom`).
  That is the cost of a displacement;
* a full core and a full orbit fit the bound of their lists (`AttestingSetFits`).
  The earlier entry loop `updateCore` also needs `CORE_SIZE ≠ 0`.
* the seed of `w` exists and the registry fits the shuffle, as at the upgrade.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config}

/-- The effective balance at an index of the registry is read. -/
theorem effectiveBalanceAt_exists_ok {fork : Fork} {state : BeaconState preset fork}
    {index : ValidatorIndex} (inside : index.toNat < state.validators.data.size) :
    ∃ balance, effectiveBalanceAt state index = .ok balance := by
  unfold effectiveBalanceAt
  simp [getValidator, Array.getElem?_eq_getElem inside, bind, Except.bind, pure, Except.pure]

/-- The ranking fold of `getLowestBalanceCoreValidator` returns one of the ranked pairs. -/
private theorem lowest_fold_mem (rest : List (Gwei × Nat × ValidatorIndex)) :
    ∀ first : Gwei × Nat × ValidatorIndex,
      rest.foldl (fun a b => if coreRankBefore a b then b else a)
        first ∈ first :: rest := by
  induction rest with
  | nil => intro first; simp
  | cons next rest ih =>
    intro first
    simp only [List.foldl_cons]
    split
    · have := ih next
      simp only [List.mem_cons] at this ⊢
      tauto
    · have := ih first
      simp only [List.mem_cons] at this ⊢
      tauto

private theorem rank_exists {state : BeaconState preset fork} {epoch : Epoch} {seed : Bytes32}
    (seedOk : getSeed state epoch DOMAIN_ORBIT = .ok seed)
    (cap : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {i : ValidatorIndex} (inside : i.toNat < state.validators.data.size) :
    ∃ r, getCoreRank state epoch i = .ok r := by
  have fits := cap state.validators.data[i.toNat] (Array.getElem_mem inside)
  simp [getCoreRank, effectiveBalanceAt, getValidator, Array.getElem?_eq_getElem inside,
    coreRank, seedOk, liftArith, subChecked, fits, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem rank_index {state : BeaconState preset fork} {epoch : Epoch} {i : ValidatorIndex}
    {r : Gwei × Nat × ValidatorIndex} (ok : getCoreRank state epoch i = .ok r) : r.2.2 = i := by
  unfold getCoreRank at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  unfold coreRank at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  cases ok
  rfl

/-- A nonempty core has a last validator in rank order when its seed and deficits can be read. -/
theorem getLowestBalanceCoreValidator_exists_ok {fork : Fork} {state : BeaconState preset fork}
    {epoch : Epoch} {seed : Bytes32} (seedOk : getSeed state epoch DOMAIN_ORBIT = .ok seed)
    (cap : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {core : List ValidatorIndex} (nonempty : core ≠ [])
    (inside : ∀ index ∈ core, index.toNat < state.validators.data.size) :
    ∃ lowest, getLowestBalanceCoreValidator state epoch core = .ok lowest ∧ lowest ∈ core := by
  obtain ⟨ranked, rankedOk⟩ := mapM_exists_ok (xs := core)
    (f := getCoreRank state epoch) fun index member => rank_exists seedOk cap (inside index member)
  -- Each ranked pair names a validator of the core.
  have named : ∀ p ∈ ranked, p.2.2 ∈ core := fun p member => by
    obtain ⟨index, indexMember, ok⟩ := mapM_ok_mem rankedOk p member
    rw [rank_index ok]
    exact indexMember
  unfold getLowestBalanceCoreValidator
  rw [rankedOk]
  cases ranked with
  | nil =>
    have := mapM_ok_length rankedOk
    simp only [List.length_nil] at this
    exact absurd (List.eq_nil_of_length_eq_zero this.symm) nonempty
  | cons first rest =>
    refine ⟨_, rfl, named _ ?_⟩
    exact lowest_fold_mem rest first

/-- The lowest-balance core validator that is read is a member of the core. -/
theorem getLowestBalanceCoreValidator_mem {fork : Fork} {state : BeaconState preset fork}
    {epoch : Epoch} {core : List ValidatorIndex} {lowest : ValidatorIndex}
    (computed : getLowestBalanceCoreValidator state epoch core = .ok lowest) : lowest ∈ core := by
  unfold getLowestBalanceCoreValidator at computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  -- Each ranked pair names a validator of the core.
  have named : ∀ p ∈ ranked, p.2.2 ∈ core := fun p member => by
    obtain ⟨index, indexMember, ok⟩ := mapM_ok_mem rankedOk p member
    simpa only [rank_index ok] using indexMember
  cases ranked with
  | nil => cases computed
  | cons first rest =>
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact named _ (lowest_fold_mem rest first)

/-- Suppose the core and the entrants are in the registry, and a full core has a validator.

Then the entry loop succeeds.

The core it returns stays in the registry.

It has at most the larger of `CORE_SIZE` and the starting core length. -/
theorem admitEntrants_exists_ok {fork : Fork} {state : BeaconState preset fork}
    {epoch : Epoch} {seed : Bytes32} (seedOk : getSeed state epoch DOMAIN_ORBIT = .ok seed)
    (cap : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (coreSize : config.CORE_SIZE ≠ 0) :
    ∀ {core entrants : List ValidatorIndex} {budget : Gwei},
      (∀ index ∈ core, index.toNat < state.validators.data.size) →
      (∀ index ∈ entrants, index.toNat < state.validators.data.size) →
      ∃ core' kept, admitEntrants config state epoch core entrants budget = .ok (core', kept) ∧
        core'.length ≤ max config.CORE_SIZE.toNat core.length
  | core, [], budget, _, _ => ⟨core, 0, rfl, le_max_right _ _⟩
  | core, index :: rest, budget, coreIn, entrantsIn => by
    have indexIn := entrantsIn index (List.mem_cons_self ..)
    have restIn := fun i member => entrantsIn i (List.mem_cons_of_mem _ member)
    have positive : 0 < config.CORE_SIZE.toNat := by
      rcases Nat.eq_zero_or_pos config.CORE_SIZE.toNat with zero | pos
      · exact absurd (UInt64.toNat_inj.mp (by simpa using zero)) coreSize
      · exact pos
    obtain ⟨balance, balanceOk⟩ := effectiveBalanceAt_exists_ok indexIn
    -- A full core has a lowest-balance validator in the registry.
    have full : config.CORE_SIZE.toNat ≤ core.length → ∃ lowest,
        getLowestBalanceCoreValidator state epoch core = .ok lowest ∧ lowest ∈ core := fun le =>
      getLowestBalanceCoreValidator_exists_ok seedOk cap
        (fun nil => by rw [nil, List.length_nil] at le; omega) coreIn
    obtain ⟨can, canOk⟩ : ∃ can, canEnterCore config state epoch core index = .ok can := by
      unfold canEnterCore
      by_cases free : core.length < config.CORE_SIZE.toNat
      · exact ⟨true, by simp [free, pure, Except.pure]⟩
      · obtain ⟨lowest, lowestOk, lowestIn⟩ := full (Nat.le_of_not_lt free)
        obtain ⟨low, lowOk⟩ := rank_exists seedOk cap (coreIn lowest lowestIn)
        obtain ⟨rank, rankOk⟩ := rank_exists seedOk cap indexIn
        exact ⟨coreRankBefore rank low, by simp [free, lowestOk, lowOk, rankOk, bind,
          Except.bind, pure, Except.pure]⟩
    -- Entering keeps the core in the registry and within its size.
    obtain ⟨entered, enteredOk, enteredIn, enteredLength⟩ : ∃ entered,
        enterCore config state epoch core index = .ok entered ∧
        (∀ i ∈ entered, i.toNat < state.validators.data.size) ∧
        entered.length ≤ max config.CORE_SIZE.toNat core.length := by
      unfold enterCore
      by_cases free : core.length < config.CORE_SIZE.toNat
      · refine ⟨core.insert index, by simp [free, pure, Except.pure], fun i member => ?_, ?_⟩
        · rcases List.mem_insert_iff.mp member with rfl | old
          · exact indexIn
          · exact coreIn i old
        · have insertLe : (core.insert index).length ≤ core.length + 1 := by
            rw [List.length_insert]; split <;> omega
          omega
      · obtain ⟨lowest, lowestOk, lowestIn⟩ := full (Nat.le_of_not_lt free)
        refine ⟨(core.erase lowest).insert index, by simp [free, lowestOk, bind, Except.bind,
          pure, Except.pure], fun i member => ?_, ?_⟩
        · rcases List.mem_insert_iff.mp member with rfl | old
          · exact indexIn
          · exact coreIn i (List.mem_of_mem_erase old)
        · have insertLe : ((core.erase lowest).insert index).length ≤
              (core.erase lowest).length + 1 := by
            rw [List.length_insert]; split <;> omega
          have erased := List.length_erase_of_mem lowestIn
          have : 0 < core.length := List.length_pos_of_mem lowestIn
          omega
    obtain ⟨core', kept, restOk, restLength⟩ :=
      admitEntrants_exists_ok seedOk cap coreSize (core := entered) (budget := budget - balance) enteredIn
        restIn
    by_cases stop : can = false
    · refine ⟨core, 0, ?_, le_max_right _ _⟩
      simp [admitEntrants, canOk, stop, bind, Except.bind, pure, Except.pure]
    by_cases wait : budget < balance
    · refine ⟨core, budget, ?_, le_max_right _ _⟩
      simp [admitEntrants, canOk, stop, balanceOk, wait, bind, Except.bind, pure, Except.pure]
    refine ⟨core', kept, ?_, restLength.trans (max_le (le_max_left _ _) enteredLength)⟩
    simp [admitEntrants, canOk, stop, balanceOk, wait, enteredOk, restOk, bind, Except.bind]

/-! ## The core -/

/-- The effective balance at an index of the registry is the one `effectiveBalanceOf` reads. -/
theorem effectiveBalanceAt_eq {fork : Fork} {state : BeaconState preset fork}
    {index : ValidatorIndex} (inside : index.toNat < state.validators.data.size) :
    effectiveBalanceAt state index = .ok (effectiveBalanceOf state index) := by
  unfold effectiveBalanceAt effectiveBalanceOf
  simp [getValidator, Array.getElem?_eq_getElem inside, bind, Except.bind, pure, Except.pure]

/-- Take the checked sum of the effective balances at indices of the registry.

It succeeds when the start plus their sum fits 64 bits, and it is that sum. -/
theorem foldlM_effectiveBalance_exists_ok {fork : Fork} {state : BeaconState preset fork} :
    ∀ {indices : List ValidatorIndex} {start : Gwei},
      (∀ index ∈ indices, index.toNat < state.validators.data.size) →
      start.toNat + (indices.map fun index => (effectiveBalanceOf state index).toNat).sum <
        2 ^ 64 →
      ∃ total, indices.foldlM (fun sum index => do
          liftArith (addChecked sum (← effectiveBalanceAt state index))) start = .ok total ∧
        total.toNat =
          start.toNat + (indices.map fun index => (effectiveBalanceOf state index).toNat).sum
  | [], start, _, _ => ⟨start, rfl, by simp⟩
  | index :: rest, start, inside, room => by
    have here := effectiveBalanceAt_eq (inside index (List.mem_cons_self ..))
    simp only [List.map_cons, List.sum_cons] at room
    have fits : start.toNat + (effectiveBalanceOf state index).toNat < 2 ^ 64 := by omega
    obtain ⟨next, nextOk⟩ : ∃ next, addChecked start (effectiveBalanceOf state index) = .ok next :=
      ⟨_, (addChecked_ok_iff (c := start + effectiveBalanceOf state index)).mpr
        ⟨fits, toNat_add_of_lt fits⟩⟩
    have value := (addChecked_ok_iff.mp nextOk).2
    obtain ⟨total, totalOk, totalValue⟩ := foldlM_effectiveBalance_exists_ok (start := next)
      (fun i member => inside i (List.mem_cons_of_mem _ member)) (by omega)
    refine ⟨total, ?_, ?_⟩
    · simp only [List.foldlM_cons, here, liftArith, nextOk, Except.mapError, bind, Except.bind]
      exact totalOk
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Distinct indices of the registry hold at most the sum of the effective balances. -/
theorem sum_effectiveBalanceOf_le {fork : Fork} {state : BeaconState preset fork}
    {indices : List ValidatorIndex} (distinct : indices.Nodup)
    (inside : ∀ index ∈ indices, index.toNat < state.validators.data.size) :
    (indices.map fun index => (effectiveBalanceOf state index).toNat).sum ≤
      effectiveBalanceSum state := by
  rw [← sumMarked_markIndices_eq_sum state distinct inside, sumMarked_eq_sum,
    effectiveBalanceSum_eq_sum_range]
  refine sum_map_le_sum_map fun j _ => ?_
  split <;> omega

/-- A list without repeats whose entries are in another list is at most as long. -/
private theorem length_le_of_nodup_subset {l l' : List ValidatorIndex} (distinct : l.Nodup)
    (sub : ∀ x ∈ l, x ∈ l') : l.length ≤ l'.length :=
  (distinct.subperm sub).length_le

/-- Suppose `updateCore` reads the stored set of the epoch before.

Suppose all its members and candidates are in the registry.

Suppose the leak test reads, and the entry budget fits 64 bits.

Then `updateCore` succeeds.

The core it returns has at most `CORE_SIZE` validators or as many as the core before. -/
theorem updateCore_exists_ok {state : BeaconState preset .pq} (pq : Fork.pq ≤ Fork.pq)
    {epoch previousEpoch : Epoch} {candidates : List ValidatorIndex}
    {previousSet : AttestingSet preset} {churn : Gwei}
    {seed : Bytes32} (seedOk : getSeed state epoch DOMAIN_ORBIT = .ok seed)
    (cap : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (previousIs : subChecked epoch 1 = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    (membersIn : ∀ index ∈ previousSet.members, index.toNat < state.validators.data.size)
    (candidatesIn : ∀ index ∈ candidates, index.toNat < state.validators.data.size)
    (finalized : FinalizedSettled state)
    (churnOk : getCoreEntryChurnLimitBeforeDrift config state = .ok churn)
    (coreRoom : (state.coreEntryBalance pq).toNat + churn.toNat + effectiveBalanceSum state <
      2 ^ 64)
    (coreSize : config.CORE_SIZE ≠ 0) :
    ∃ after core, updateCore config state pq epoch candidates = .ok (after, core) ∧
      core.length ≤ max config.CORE_SIZE.toNat previousSet.core.data.size := by
  have coreIn : ∀ index ∈ previousSet.core.data.toList,
      index.toNat < state.validators.data.size := fun index member =>
    membersIn index ((Base.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ member))
  -- The previous core cut to the candidates, and the validators of it that left.
  let kept := (previousSet.core.data.toList.filter (candidates.contains ·)).eraseDups
  let left := (previousSet.core.data.toList.filter (!kept.contains ·)).eraseDups
  have keptIn : ∀ index ∈ kept, index.toNat < state.validators.data.size := fun index member =>
    coreIn index (List.mem_filter.mp (List.mem_eraseDups.mp member)).1
  have leftIn : ∀ index ∈ left, index.toNat < state.validators.data.size := fun index member =>
    coreIn index (List.mem_filter.mp (List.mem_eraseDups.mp member)).1
  have keptLength : kept.length ≤ previousSet.core.data.size := by
    have := length_le_of_nodup_subset (l := kept) (l' := previousSet.core.data.toList)
      (nodup_eraseDups _) fun x member => (List.mem_filter.mp (List.mem_eraseDups.mp member)).1
    simpa using this
  have leftSum : (left.map fun index => (effectiveBalanceOf state index).toNat).sum ≤
      effectiveBalanceSum state := sum_effectiveBalanceOf_le (nodup_eraseDups _) leftIn
  obtain ⟨departed, departedOk, departedValue⟩ :=
    foldlM_effectiveBalance_exists_ok (start := 0) leftIn
      (by simp only [show (0 : Gwei).toNat = 0 from rfl]; omega)
  simp only [show (0 : Gwei).toNat = 0 from rfl, Nat.zero_add] at departedValue
  -- The fold as `updateCore` writes it, with the cut core spelled out.
  have departedOk' : ((previousSet.core.data.toList.filter
      (!((previousSet.core.data.toList.filter (candidates.contains ·)).eraseDups).contains ·)
      ).eraseDups.foldlM (fun sum index => do
        liftArith (addChecked sum (← effectiveBalanceAt state index))) 0) = .ok departed :=
    departedOk
  -- The leak test reads the delay since finality, which is not negative.
  obtain ⟨delay, delayOk⟩ : ∃ delay,
      subChecked (getPreviousEpoch state) state.finalizedCheckpoint.epoch = .ok delay :=
    ⟨_, subChecked_ok_iff.mpr ⟨UInt64.le_iff_toNat_le.mp finalized,
      UInt64.toNat_sub_of_le _ _ finalized⟩⟩
  have leakOk : inInactivityLeak state =
      .ok (decide (preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay)) := by
    simp [inInactivityLeak, liftArith, delayOk, Except.mapError, bind, Except.bind, pure,
      Except.pure]
  have stepRoom : (state.coreEntryBalance pq).toNat + churn.toNat < 2 ^ 64 := by omega
  obtain ⟨withChurn, withChurnOk⟩ : ∃ withChurn,
      addChecked (state.coreEntryBalance pq) churn = .ok withChurn :=
    ⟨_, addChecked_ok_iff.mpr ⟨stepRoom, toNat_add_of_lt stepRoom⟩⟩
  have withChurnValue := (addChecked_ok_iff.mp withChurnOk).2
  have budgetRoom : withChurn.toNat + departed.toNat < 2 ^ 64 := by omega
  obtain ⟨budget, budgetOk⟩ : ∃ budget, addChecked withChurn departed = .ok budget :=
    ⟨_, addChecked_ok_iff.mpr ⟨budgetRoom, toNat_add_of_lt budgetRoom⟩⟩
  have leakRoom : (state.coreEntryBalance pq).toNat + departed.toNat < 2 ^ 64 := by omega
  obtain ⟨banked, bankedOk⟩ : ∃ banked,
      addChecked (state.coreEntryBalance pq) departed = .ok banked :=
    ⟨_, addChecked_ok_iff.mpr ⟨leakRoom, toNat_add_of_lt leakRoom⟩⟩
  obtain ⟨entrants, entrantsOk⟩ :=
    getCoreEntrants_exists_ok (state := state) (core := kept) candidatesIn seedOk
      (fun _ _ _ v read _ => cap v (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp read)))
  have entrantsIn : ∀ index ∈ entrants, index.toNat < state.validators.data.size :=
    fun index member => candidatesIn index (mem_of_getCoreEntrants entrantsOk index member)
  obtain ⟨core', kept', admittedOk, admittedLength⟩ :=
    admitEntrants_exists_ok (config := config) seedOk cap coreSize (core := kept) (budget := budget) keptIn
      entrantsIn
  by_cases bank : (decide (preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay) && !kept.isEmpty) = true
  · let leaked : BeaconState preset .pq :=
      { state with coreEntryBalance := fun _ => min banked preset.MAX_EFFECTIVE_BALANCE_ELECTRA }
    refine ⟨leaked, kept.mergeSort, ?_, ?_⟩
    · have previousRead : liftArith (subChecked epoch 1) = .ok previousEpoch := by
        simp [liftArith, previousIs, Except.mapError]
      unfold updateCore
      rw [previousRead, ok_bind, previousOk, ok_bind]
      dsimp only
      rw [departedOk', ok_bind, leakOk, ok_bind, ite_eq_left bank]
      simp only [bankedOk, Base.mergeSort_eq, liftArith, Except.mapError,
        bind, Except.bind, pure, Except.pure]
      rfl
    · rw [List.length_mergeSort]
      exact keptLength.trans (le_max_right _ _)
  · refine ⟨{ state with coreEntryBalance := fun _ => kept' }, core'.mergeSort, ?_, ?_⟩
    · have previousRead : liftArith (subChecked epoch 1) = .ok previousEpoch := by
        simp [liftArith, previousIs, Except.mapError]
      unfold updateCore
      rw [previousRead, ok_bind, previousOk, ok_bind]
      dsimp only
      rw [departedOk', ok_bind, leakOk, ok_bind, ite_eq_right bank]
      have entrantsOk' : getCoreEntrants state epoch
          (previousSet.core.data.toList.filter (fun x => candidates.contains x)).eraseDups
          candidates = .ok entrants := entrantsOk
      have admittedOk' : admitEntrants config state epoch
          (previousSet.core.data.toList.filter (fun x => candidates.contains x)).eraseDups
          entrants budget = .ok (core', kept') := admittedOk
      simp only [churnOk, Base.mergeSort_eq,
        withChurnOk, budgetOk, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure]
      rw [entrantsOk']
      dsimp only
      rw [admittedOk']
    · rw [List.length_mergeSort]
      exact admittedLength.trans (max_le_max (le_refl _) keptLength)

/-- The previous core validators that are still active are read for validators of the registry.
-/
theorem activeKept_exists_ok {fork : Fork} {state : BeaconState preset fork} {epoch : Epoch}
    {previous : List ValidatorIndex}
    (inside : ∀ index ∈ previous, index.toNat < state.validators.data.size) :
    ∃ active, previous.filterMapM (fun index => do
      return if isActiveValidator (← getValidator state index) epoch then some index
        else none : ValidatorIndex → Except AccessorError (Option ValidatorIndex)) =
      .ok active :=
  filterMapM_ok_of_forall fun index member =>
    ⟨if isActiveValidator (state.validators.data[index.toNat]'(inside index member)) epoch
      then some index else none,
      by simp [getValidator, Array.getElem?_eq_getElem (inside index member), bind, Except.bind,
        pure, Except.pure]⟩

/-- The entry walk over validators of the registry succeeds.

Each cost fits 64 bits when three times the largest effective balance does.

An entrant displaces only while a validator stays.

That holds when the entrants fit the free seats beside those admitted.
-/
theorem walkCoreEntrants_exists_ok {fork : Fork} {state : BeaconState preset fork}
    (cap : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (costRoom : 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64) :
    ∀ {staying admitted entrants : List ValidatorIndex} {budget : Gwei},
      (∀ index ∈ staying, index.toNat < state.validators.data.size) →
      (∀ index ∈ entrants, index.toNat < state.validators.data.size) →
      admitted.length + entrants.length ≤ config.CORE_SIZE.toNat →
      ∃ result, walkCoreEntrants config state staying admitted entrants budget = .ok result
  | staying, admitted, [], budget, _, _, _ => ⟨_, rfl⟩
  | staying, admitted, index :: rest, budget, stayingIn, entrantsIn, fits => by
    simp only [List.length_cons] at fits
    have capped : ∀ i, (hi : i.toNat < state.validators.data.size) →
        (effectiveBalanceOf state i).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
      fun i hi => by
        unfold effectiveBalanceOf
        simp only [Array.getElem?_eq_getElem hi]
        exact UInt64.le_iff_toNat_le.mp (cap _ (Array.getElem_mem hi))
    have here := effectiveBalanceAt_eq (entrantsIn index List.mem_cons_self)
    have hereCap := capped index (entrantsIn index List.mem_cons_self)
    -- The cost is read and fits 64 bits.
    obtain ⟨cost, costOk⟩ : ∃ cost, coreEntrantCost state staying
        (decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length))
        (effectiveBalanceOf state index) = .ok cost := by
      unfold coreEntrantCost
      cases displaces : decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length)
      · exact ⟨_, rfl⟩
      · simp only [↓reduceIte]
        cases last : staying.getLast? with
        | none =>
          have empty : staying = [] := List.getLast?_eq_none_iff.mp last
          subst empty
          simp only [List.length_nil, Nat.zero_add, decide_eq_true_eq] at displaces
          omega
        | some lowest =>
          have lowestIn := stayingIn lowest (List.mem_of_getLast? last)
          have there := effectiveBalanceAt_eq lowestIn
          have thereCap := capped lowest lowestIn
          have twoRoom : (2 : UInt64).toNat * (effectiveBalanceOf state lowest).toNat < 2 ^ 64 := by
            rw [show (2 : UInt64).toNat = 2 from rfl]
            omega
          obtain ⟨twice, twiceOk⟩ : ∃ twice, mulChecked 2 (effectiveBalanceOf state lowest) =
              .ok twice :=
            ⟨2 * effectiveBalanceOf state lowest, by simp only [mulChecked, twoRoom, ↓reduceIte]⟩
          have twiceValue := (mulChecked_ok_iff.mp twiceOk).2
          have sumRoom : (effectiveBalanceOf state index).toNat + twice.toNat < 2 ^ 64 := by
            rw [twiceValue, show (2 : UInt64).toNat = 2 from rfl]
            omega
          obtain ⟨sum, sumOk⟩ : ∃ sum, addChecked (effectiveBalanceOf state index) twice =
              .ok sum := ⟨_, addChecked_ok_iff.mpr ⟨sumRoom, toNat_add_of_lt sumRoom⟩⟩
          exact ⟨sum, by simp [there, twiceOk, sumOk, liftArith, Except.mapError, bind,
            Except.bind]⟩
    unfold walkCoreEntrants
    rw [here, ok_bind]
    dsimp only
    rw [costOk, ok_bind]
    split
    · exact ⟨_, rfl⟩
    · have fits' : (admitted ++ [index]).length + rest.length ≤ config.CORE_SIZE.toNat := by
        simp only [List.length_append, List.length_singleton]
        omega
      refine walkCoreEntrants_exists_ok cap costRoom (fun i member => ?_)
        (fun i member => entrantsIn i (List.mem_cons_of_mem _ member)) fits'
      split at member
      · exact stayingIn i (List.dropLast_subset _ member)
      · exact stayingIn i member

/-- `computeCoreIndicesFrom` succeeds when it reads the stored set of the epoch before.

All its members and candidates must be in the registry, and the leak test must read.

The entry budget, the carried balance plus the churn, must fit 64 bits.

So must three times the largest effective balance, the cost of a displacement.

The core it returns has at most `CORE_SIZE` validators or as many as the core before. -/
theorem computeCoreIndicesFrom_exists_ok {state : BeaconState preset .pq} (pq : Fork.pq ≤ Fork.pq)
    {epoch previousEpoch : Epoch} {candidates : List ValidatorIndex}
    {previousSet : AttestingSet preset} {churn : Gwei}
    {seed : Bytes32} (seedOk : getSeed state epoch DOMAIN_ORBIT = .ok seed)
    (cap : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (previousIs : subChecked epoch 1 = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    (membersIn : ∀ index ∈ previousSet.members, index.toNat < state.validators.data.size)
    (candidatesIn : ∀ index ∈ candidates, index.toNat < state.validators.data.size)
    (finalized : FinalizedSettled state)
    (churnOk : getCoreEntryChurnLimit config state = .ok churn)
    (coreRoom : (state.coreEntryBalance pq).toNat + churn.toNat < 2 ^ 64)
    (costRoom : 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64) :
    ∃ after core, computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core) ∧
      core.length ≤ max config.CORE_SIZE.toNat previousSet.core.data.size := by
  have coreIn : ∀ index ∈ previousSet.core.data.toList,
      index.toNat < state.validators.data.size := fun index member =>
    membersIn index ((Base.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ member))
  obtain ⟨active, activeOk⟩ := activeKept_exists_ok (epoch := epoch) coreIn
  obtain ⟨activeSub, -⟩ := activeKept_spec activeOk
  let kept := active.eraseDups
  have keptIn : ∀ index ∈ kept, index.toNat < state.validators.data.size := fun index member =>
    coreIn index (activeSub.subset (List.mem_eraseDups.mp member))
  obtain ⟨delay, delayOk⟩ : ∃ delay,
      subChecked (getPreviousEpoch state) state.finalizedCheckpoint.epoch = .ok delay :=
    ⟨_, subChecked_ok_iff.mpr ⟨UInt64.le_iff_toNat_le.mp finalized,
      UInt64.toNat_sub_of_le _ _ finalized⟩⟩
  have leakOk : inInactivityLeak state =
      .ok (decide (preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay)) := by
    simp [inInactivityLeak, liftArith, delayOk, Except.mapError, bind, Except.bind, pure,
      Except.pure]
  obtain ⟨budget, budgetOk⟩ : ∃ budget, addChecked (state.coreEntryBalance pq) churn = .ok budget :=
    ⟨_, addChecked_ok_iff.mpr ⟨coreRoom, toNat_add_of_lt coreRoom⟩⟩
  have previousRead : liftArith (subChecked epoch 1) = .ok previousEpoch := by
    simp [liftArith, previousIs, Except.mapError]
  -- The computation succeeds; its bounds give the length.
  suffices ok : ∃ after core,
      computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core) by
    obtain ⟨after, core, coreOk⟩ := ok
    obtain ⟨previousEpoch', previousSet', previousRead', previousOk', length, -⟩ :=
      computeCoreIndicesFrom_bounds coreOk
    obtain rfl : previousEpoch' = previousEpoch :=
      Except.ok.inj (previousRead'.symm.trans previousRead)
    obtain rfl : previousSet' = previousSet := Except.ok.inj (previousOk'.symm.trans previousOk)
    exact ⟨after, core, coreOk, length⟩
  unfold computeCoreIndicesFrom
  rw [previousRead, ok_bind, previousOk, ok_bind]
  dsimp only
  rw [activeOk, ok_bind, leakOk, ok_bind]
  by_cases bank : (decide (preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay) && !kept.isEmpty) = true
  · rw [ite_eq_left bank]
    exact ⟨_, _, rfl⟩
  rw [ite_eq_right bank]
  simp only [churnOk, budgetOk, liftArith, Except.mapError, ok_bind]
  obtain ⟨nonExiting, nonExitingOk⟩ := nonExiting_exists_ok candidatesIn
  rw [nonExitingOk, ok_bind]
  have eligibleIn : ∀ index ∈ kept ++ nonExiting.filter (!kept.contains ·),
      index.toNat < state.validators.data.size := fun index member => by
    rcases List.mem_append.mp member with inKept | inRest
    · exact keptIn index inKept
    · exact candidatesIn index
        ((nonExiting_sublist nonExitingOk).subset (List.mem_filter.mp inRest).1)
  obtain ⟨sorted, sortedOk⟩ := sortByCoreRank_exists_ok seedOk cap eligibleIn
  rw [sortedOk, ok_bind]
  have targetIn : ∀ index ∈ (sorted.take config.CORE_SIZE.toNat).filter (!kept.contains ·),
      index.toNat < state.validators.data.size := fun index member =>
    eligibleIn index ((sortByCoreRank_perm sortedOk).mem_iff.mp
      (List.mem_of_mem_take (List.mem_filter.mp member).1))
  obtain ⟨staying, stayingOk⟩ := sortByCoreRank_exists_ok seedOk cap keptIn
  rw [stayingOk, ok_bind]
  have stayingIn : ∀ index ∈ staying, index.toNat < state.validators.data.size :=
    fun index member => keptIn index ((sortByCoreRank_perm stayingOk).mem_iff.mp member)
  have entrantsFit : ([] : List ValidatorIndex).length +
      ((sorted.take config.CORE_SIZE.toNat).filter (!kept.contains ·)).length ≤
        config.CORE_SIZE.toNat := by
    have := List.length_filter_le (!kept.contains ·) (sorted.take config.CORE_SIZE.toNat)
    have := List.length_take_le config.CORE_SIZE.toNat sorted
    simp only [List.length_nil, Nat.zero_add]
    omega
  obtain ⟨⟨staying', admitted, left⟩, walkOk⟩ := walkCoreEntrants_exists_ok (config := config)
    (budget := budget) cap costRoom stayingIn targetIn entrantsFit
  rw [walkOk, ok_bind]
  obtain ⟨entered, displaced, prefixOk, admittedEq, stayingEq, -, -, -, -⟩ :=
    walkCoreEntrants_spec walkOk
  obtain ⟨ranked, rankedOk⟩ := sortByCoreRank_exists_ok (indices := staying' ++ admitted) seedOk
    cap fun index member => by
      rcases List.mem_append.mp member with front | entered
      · exact stayingIn index (stayingEq ▸ List.mem_append_left _ front)
      · simp only [List.nil_append] at admittedEq
        exact targetIn index (prefixOk.subset (admittedEq ▸ entered))
  rw [rankedOk, ok_bind]
  exact ⟨_, _, rfl⟩

/-! ## The update -/

/-- From PQ, the attesting-set update of an epoch succeeds.

It writes the set of `w = c + 2`, where `c` is the current epoch, and reads the core of `c + 1`.

The ring window holds that set, and its members are in the registry.

The seed of `w` exists, and the registry and the rounds fit the shuffle.

The entry budget fits 64 bits. -/
theorem processAttestingSetUpdate_exists_ok {fork : Fork} {state : BeaconState preset fork}
    -- The fork is PQ or later, and the preset has the ring window.
    (pq : .pq ≤ fork) (window : RingWindow preset)
    -- A read of an attesting set succeeds exactly in the window of the current epoch.
    (ring : RingHolds state (getCurrentEpoch state).toNat)
    -- Each member of a set that is read is a registry position.
    (inRange : AttestingSetsInRange state)
    -- The registry has at most `2^40` validators.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The current epoch plus the least seed lookahead, one and the mix history fits in 64 bits.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The least seed lookahead is below the length of the mix history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The finalized epoch is at most the previous one, and a full core and orbit fit the set limit.
    (finalized : FinalizedSettled state) (fits : AttestingSetFits preset config)
    -- Each effective balance is at most the Izar cap.
    (cap : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The churn limit of core entries is `churn`.
    {churn : Gwei} (churnOk : getCoreEntryChurnLimit config state = .ok churn)
    -- The core entry balance plus the churn fits in 64 bits.
    (coreRoom : (state.coreEntryBalance pq).toNat + churn.toNat < 2 ^ 64)
    -- Three times the Izar cap fits in 64 bits.
    (costRoom : 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64) :
    -- The update of the attesting sets succeeds.
    ∃ after, processAttestingSetUpdate config state pq = .ok after := by
  -- PQ is the last fork, so the state is at PQ.
  obtain rfl : fork = .pq := by cases fork <;> first | rfl | exact absurd pq (by decide)
  have one : preset.MIN_SEED_LOOKAHEAD.toNat = 1 := by rw [window.1]; rfl
  -- The written epoch `w = c + 2`, and the epoch before it, `c + 1`.
  have wRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
    omega
  obtain ⟨shifted, shiftedOk⟩ : ∃ shifted,
      addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD = .ok shifted :=
    ⟨_, addChecked_ok_iff.mpr ⟨wRoom, toNat_add_of_lt wRoom⟩⟩
  have shiftedValue := (addChecked_ok_iff.mp shiftedOk).2
  have wRoom' : shifted.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    rw [shiftedValue, UInt64.toNat_one]; omega
  obtain ⟨w, wOk⟩ : ∃ w, addChecked shifted 1 = .ok w :=
    ⟨_, addChecked_ok_iff.mpr ⟨wRoom', toNat_add_of_lt wRoom'⟩⟩
  have wValue := (addChecked_ok_iff.mp wOk).2
  rw [UInt64.toNat_one] at wValue
  have previousRoom : (1 : UInt64).toNat ≤ w.toNat := by rw [UInt64.toNat_one]; omega
  obtain ⟨previousEpoch, previousIs⟩ : ∃ e, subChecked w 1 = .ok e :=
    ⟨_, subChecked_ok_iff.mpr ⟨previousRoom, UInt64.toNat_sub_of_le _ _
      (UInt64.le_iff_toNat_le.mpr previousRoom)⟩⟩
  have previousValue := (subChecked_ok_iff.mp previousIs).2
  rw [UInt64.toNat_one] at previousValue
  -- The ring window holds the set of `c + 1`.
  obtain ⟨previousSet, previousOk⟩ := ring.held (e := previousEpoch) ⟨by omega, by omega⟩ pq
  have membersIn := inRange pq previousEpoch previousSet previousOk
  obtain ⟨candidates, candidatesOk, candidatesLength, candidatesIn⟩ :=
    getAttestingCandidates_exists_ok (state := state) (epoch := w) (few.trans (by decide))
  obtain ⟨_, seedOk⟩ := getSeed_ok (state := state) (epoch := w) DOMAIN_ORBIT (by omega) lookahead
  obtain ⟨updated, core, coreOk, coreLength⟩ := computeCoreIndicesFrom_exists_ok (config := config)
    pq seedOk cap previousIs previousOk membersIn candidatesIn finalized churnOk coreRoom costRoom
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  -- The core fits the bound of its list: at most `CORE_SIZE`, or as long as a stored core.
  have coreFits : core.length ≤ preset.ATTESTING_SET_LIMIT.toNat := by
    have stored := previousSet.core.bound
    unfold AttestingSetFits at fits
    omega
  obtain ⟨attestingSet, setOk⟩ := computeAttestingSet_exists_ok (config := config)
    (state := { state with coreEntryBalance := fun _ => kept }) (epoch := w) (core := core)
    (candidates := candidates) (by omega) lookahead (candidatesLength.trans few)
    rounds coreFits (by unfold AttestingSetFits at fits; omega)
  have nonzero : preset.ATTESTING_SET_EPOCHS ≠ 0 := by rw [window.2]; decide
  rw [processAttestingSetUpdate_eq]
  simp only [liftArith, shiftedOk, wOk, Except.mapError, bind, Except.bind, candidatesOk]
  rw [show computeCoreIndicesFrom config state pq w candidates = _ from coreOk]
  dsimp only
  rw [setOk]
  simp [writeCircular, nonzero, pure, Except.pure]

end EthLib.Consensus
