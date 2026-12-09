import PqRing.Model
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.ShufflePermutation

/-!
# The upgrade's attesting sets and the first update after it

Ring rows U1, U2, U3, U5, the burst and M5 of L8 (#13 r554, r558, r570, r585, r595), against
`PqRing.Model`, which translates consensus-specs `pq-fast/gloas-min-ring` at fa80959a1.

- U1, U2, U5: the set that `computeUpgradeAttestingSet` returns for one epoch.
- U3: the upgrade writes the sets of F and F+1, and the slots of F+2 and F+3, which hold F−2
  and F−1, stay empty; with the fork epoch at F, every epoch before F has no active indices.
- Burst: the first update after the upgrade adds at most one entry budget to the core, and each
  removal is a validator that left the candidates or was displaced by an entrant with more
  effective balance.
- M5: the orbit has no duplicates when the registered indices have none.
- U4 and U6 (candidate carry) are deferred: the model starts from the upgraded state (r595).
-/

namespace EthLib.Consensus.Ring.UpgradeSets

open Base

variable {preset : Preset}

/-- `j` ranks after `i` in `(−EB, index)`: smaller EB, or equal EB and a higher index. -/
def ranksAfter (s : RingState preset) (i j : ValidatorIndex) : Prop :=
  effectiveBalanceOf s j < effectiveBalanceOf s i ∨
    (effectiveBalanceOf s j = effectiveBalanceOf s i ∧ i ≤ j)

/-! ## Writing a ring slot -/

theorem setAt_withSet_self (s : RingState preset) (e : Epoch) (set : AttestingSet) :
    (s.withSet e set).setAt e = set := by
  simp [RingState.setAt, RingState.withSet]

theorem setAt_withSet_of_ne (s : RingState preset) {e e' : Epoch} (set : AttestingSet)
    (apart : ringPosition e' ≠ ringPosition e) : (s.withSet e set).setAt e' = s.setAt e' := by
  simp only [RingState.setAt, RingState.withSet, Fin.getElem_fin]
  rw [Vector.getElem_set_ne]
  exact fun same => apart (Fin.ext same.symm)

/-- The orbit draws each of its members from the pool, `min ORBIT_SIZE` of them. -/
theorem computeOrbit_spec {rc : RingConfig} {s : RingState preset} {e : Epoch}
    {pool orbit : List ValidatorIndex} (ok : computeOrbit rc s e pool = .ok orbit) :
    (∀ i ∈ orbit, i ∈ pool) ∧ orbit.length = min rc.ORBIT_SIZE.toNat pool.length := by
  unfold computeOrbit at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i drawn drawnOk
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  refine ⟨fun i member => ?_, ?_⟩
  · obtain ⟨k, -, made⟩ := Base.mapM_ok_mem drawnOk i (List.mem_mergeSort.mp member)
    split at made
    · cases made
    split at made
    · cases made
      exact List.mem_of_getElem? ‹_›
    · cases made
  · rw [List.length_mergeSort, Base.mapM_ok_length drawnOk, List.length_range]

/-- A shuffled position of a draw is the shuffle of its index, below the count. -/
private theorem shuffled_position {k : Nat} {count position : UInt64} {seed : Bytes32}
    (ok : computeShuffledIndex preset k.toUInt64 count seed = .ok position) :
    k.toUInt64 < count ∧ position.toNat =
      Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat
        k.toUInt64.toNat := by
  unfold computeShuffledIndex at ok
  split at ok
  · rename_i lt
    split at ok
    · rename_i fits
      simp only [Except.ok.injEq] at ok
      subst ok
      refine ⟨lt, ?_⟩
      have bound := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
        (seed := seed) (UInt64.lt_iff_toNat_lt.mp lt)
      exact UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)
    · cases ok
  · cases ok

/-- M5's core: when the pool has no duplicates, neither has the orbit, since the draws are
distinct positions of one shuffle. -/
theorem computeOrbit_nodup {rc : RingConfig} {s : RingState preset} {e : Epoch}
    {pool orbit : List ValidatorIndex} (ok : computeOrbit rc s e pool = .ok orbit)
    (distinct : pool.Nodup) : orbit.Nodup := by
  unfold computeOrbit at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i seed _
  split at ok
  · cases ok
  rename_i count countOk
  split at ok
  · cases ok
  rename_i drawn drawnOk
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  have counted := (Uint64.ofNatChecked_ok_iff.mp (Base.mapError_ok_iff.mp countOk)).2
  have lengthEq := Base.mapM_ok_length drawnOk
  rw [List.length_range] at lengthEq
  refine (List.mergeSort_perm drawn _).nodup_iff.mpr ?_
  -- Draw `k` reads the pool at the shuffle of `k`.
  have draw : ∀ k (hk : k < drawn.length), ∃ position : UInt64,
      k.toUInt64 < count ∧ position.toNat =
        Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat
          k.toUInt64.toNat ∧ pool[position.toNat]? = some drawn[k] := by
    intro k hk
    have made := Base.mapM_ok_getElem drawnOk k (by rw [List.length_range]; omega)
    simp only [List.getElem_range] at made
    split at made
    · cases made
    rename_i position positionOk
    have shuffled :=
      shuffled_position (Base.mapError_ok_iff.mp (Base.mapError_ok_iff.mp positionOk))
    split at made
    · rename_i index found
      simp only [pure, Except.pure, Except.ok.injEq] at made
      exact ⟨position, shuffled.1, shuffled.2, made ▸ found⟩
    · cases made
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj same
  obtain ⟨pi, ltI, posI, readI⟩ := draw i hi
  obtain ⟨pj, ltJ, posJ, readJ⟩ := draw j hj
  have iLt := UInt64.lt_iff_toNat_lt.mp ltI
  have jLt := UInt64.lt_iff_toNat_lt.mp ltJ
  -- The two draws read one pool entry, so one position, since the pool has no duplicates.
  have insideI := (List.getElem?_eq_some_iff.mp readI).1
  have insideJ := (List.getElem?_eq_some_iff.mp readJ).1
  have samePosition : pi.toNat = pj.toNat := by
    apply distinct.eq_of_getElem_eq insideI insideJ
    rw [(List.getElem?_eq_some_iff.mp readI).2, (List.getElem?_eq_some_iff.mp readJ).2, same]
  rw [posI, posJ] at samePosition
  have := Shuffle.shuffledIndex_injective iLt jLt samePosition
  have iSmall : i < 2 ^ 64 := by have := count.toNat_lt; omega
  have jSmall : j < 2 ^ 64 := by have := count.toNat_lt; omega
  rwa [Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' iSmall,
    UInt64.toNat_ofNat_of_lt' jSmall] at this

/-- What `computeAttestingSet` returns: the given core, and an orbit drawn from the candidates
outside it, with their count. -/
theorem computeAttestingSet_spec {rc : RingConfig} {s : RingState preset} {e : Epoch}
    {core candidates : List ValidatorIndex} {set : AttestingSet}
    (ok : computeAttestingSet rc s e core candidates = .ok set) :
    let pool := candidates.filter (!core.contains ·)
    ∃ orbit count, computeOrbit rc s e pool = .ok orbit ∧
      arith (Uint64.ofNatChecked pool.length) = .ok count ∧ set = ⟨e, core, orbit, count⟩ := by
  unfold computeAttestingSet at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i orbit orbitOk
  split at ok
  · cases ok
  rename_i count countOk
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  exact ⟨orbit, count, orbitOk, countOk, ok.symm⟩

/-! ## One epoch of the upgrade (U1, U2, U5) -/

/-- U1: the core of the upgrade's set of `e` is exactly the sketch's: the first
`MAX_ACTIVE_VALIDATORS` of the non-exiting candidates by `(−EB, index)`, with no entry budget,
sorted by index (r585). -/
theorem computeUpgradeAttestingSet_core {config : Config} {rc : RingConfig}
    {s : RingState preset} {e : Epoch} {set : AttestingSet}
    (ok : computeUpgradeAttestingSet config rc s e = .ok set) :
    set.core = ((getCoreEntrants s [] (getAttestingCandidates s e)).take
      config.MAX_ACTIVE_VALIDATORS.toNat).mergeSort (· ≤ ·) := by
  obtain ⟨_, _, -, -, rfl⟩ := computeAttestingSet_spec ok
  rfl

/-- U2: the orbit of the upgrade's set of `e` is drawn from the candidates outside the core,
`min ORBIT_SIZE` of them, and the count is the size of that pool. -/
theorem computeUpgradeAttestingSet_orbit {config : Config} {rc : RingConfig}
    {s : RingState preset} {e : Epoch} {set : AttestingSet}
    (ok : computeUpgradeAttestingSet config rc s e = .ok set) :
    let pool := (getAttestingCandidates s e).filter (!set.core.contains ·)
    (∀ i ∈ set.orbit, i ∈ pool) ∧ (∀ i ∈ set.orbit, i ∉ set.core) ∧
      set.orbit.length = min rc.ORBIT_SIZE.toNat pool.length ∧
      set.orbitCandidateCount.toNat = pool.length ∧ set.epoch = e := by
  obtain ⟨orbit, count, orbitOk, countOk, rfl⟩ := computeAttestingSet_spec ok
  obtain ⟨inPool, length⟩ := computeOrbit_spec orbitOk
  have counted := (Uint64.ofNatChecked_ok_iff.mp (Base.mapError_ok_iff.mp countOk)).2
  refine ⟨inPool, fun i member inCore => ?_, length, counted, rfl⟩
  have := (List.mem_filter.mp (inPool i member)).2
  simp [inCore] at this

/-- U5, the upgrade case for R2: every member of the core or the orbit of the upgrade's set of
`e` is registered and an attesting candidate at `e`, so its registration is finalized. -/
theorem computeUpgradeAttestingSet_members {config : Config} {rc : RingConfig}
    {s : RingState preset} {e : Epoch} {set : AttestingSet}
    (ok : computeUpgradeAttestingSet config rc s e = .ok set)
    {i : ValidatorIndex} (member : i ∈ set.core ∨ i ∈ set.orbit) :
    i ∈ registeredIndices s ∧ isAttestingCandidate s i e = true ∧
      hasFinalizedRegistration s i = true := by
  -- Every member is a candidate: the core is taken from the entrants, the orbit from the pool.
  have candidate : i ∈ getAttestingCandidates s e := by
    rcases member with inCore | inOrbit
    · rw [computeUpgradeAttestingSet_core ok] at inCore
      have taken := List.mem_of_mem_take (List.mem_mergeSort.mp inCore)
      unfold getCoreEntrants at taken
      exact (List.mem_filter.mp (List.mem_mergeSort.mp taken)).1
    · exact (List.mem_filter.mp ((computeUpgradeAttestingSet_orbit ok).1 i inOrbit)).1
  obtain ⟨registered, chosen⟩ := List.mem_filter.mp candidate
  refine ⟨registered, chosen, ?_⟩
  unfold isAttestingCandidate at chosen
  split at chosen
  · split at chosen
    · cases chosen
    · exact chosen
  · cases chosen

/-! ## Both epochs (U3) -/

/-- The upgrade's set of an epoch reads only the beacon state, so it does not depend on the
ring's sets or budget. -/
theorem computeUpgradeAttestingSet_withSet {config : Config} {rc : RingConfig}
    (s : RingState preset) (e e' : Epoch) (set : AttestingSet) :
    computeUpgradeAttestingSet config rc (s.withSet e' set) e =
      computeUpgradeAttestingSet config rc s e := rfl

/-- U3: the upgrade writes the sets of `F` and `F + 1` only. It keeps the beacon state, leaves
no entry budget, and the slots of `F + 2` and `F + 3`, which hold `F − 2` and `F − 1`, keep the
empty set of epoch 0. -/
theorem upgradeAttestingSets_shape {config : Config} {rc : RingConfig}
    {post : BeaconState preset .pq} {s' : RingState preset}
    (ok : upgradeAttestingSets config rc post = .ok s') :
    let F := getCurrentEpoch post
    s'.beacon = post ∧ s'.coreEntryBalance = 0 ∧
      (s'.setAt F).epoch = F ∧ (s'.setAt (F + 1)).epoch = F + 1 ∧
      s'.setAt (F + 2) = .empty 0 ∧ s'.setAt (F + 3) = .empty 0 := by
  intro F
  unfold upgradeAttestingSets at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i next nextOk
  simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  rename_i first firstOk
  split at firstOk
  · cases firstOk
  rename_i firstSet firstSetOk
  simp only [Except.ok.injEq] at firstOk
  subst firstOk
  split at ok
  · cases ok
  rename_i second secondOk
  simp only [Except.ok.injEq] at ok
  subst ok
  split at secondOk
  · cases secondOk
  rename_i secondSet secondSetOk
  simp only [Except.ok.injEq] at secondOk
  subst secondOk
  have firstEpoch := (computeUpgradeAttestingSet_orbit firstSetOk).2.2.2.2
  have secondEpoch := (computeUpgradeAttestingSet_orbit secondSetOk).2.2.2.2
  have nextEq : next = F + 1 := by
    show next = getCurrentEpoch post + 1
    have := (Uint64.addChecked_ok_iff.mp (Base.mapError_ok_iff.mp nextOk)).2
    apply UInt64.toNat_inj.mp
    rw [this, UInt64.toNat_add, UInt64.toNat_one]
    have := (Uint64.addChecked_ok_iff.mp (Base.mapError_ok_iff.mp nextOk)).1
    rw [UInt64.toNat_one] at this
    omega
  subst nextEq
  -- The ring slot of `F + k` is `(F + k) % 4`, and `4` divides `2^64`.
  have slot : ∀ k : UInt64, k.toNat < 4 →
      (ringPosition (F + k)).val = (F.toNat + k.toNat) % 4 := by
    intro k _
    simp only [ringPosition, ATTESTING_SET_EPOCHS, UInt64.toNat_add]
    omega
  have apart : ∀ a b : UInt64, a.toNat < 4 → b.toNat < 4 → a.toNat ≠ b.toNat →
      ringPosition (F + a) ≠ ringPosition (F + b) := by
    intro a b ha hb ne same
    have := congrArg Fin.val same
    rw [slot a ha, slot b hb] at this
    omega
  have zero : F + 0 = F := by simp
  have position : ∀ k : UInt64, k.toNat < 4 → k.toNat ≠ 0 →
      ringPosition (F + k) ≠ ringPosition F := fun k hk nz => by
    have h := apart k 0 hk (by decide) nz
    rwa [zero] at h
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [setAt_withSet_of_ne _ _ (position 1 (by decide) (by decide)).symm, setAt_withSet_self]
    exact firstEpoch
  · rw [setAt_withSet_self]
    exact secondEpoch
  · rw [setAt_withSet_of_ne _ _ (apart 2 1 (by decide) (by decide) (by decide)),
      setAt_withSet_of_ne _ _ (position 2 (by decide) (by decide))]
    simp [RingState.setAt, initialRingState]
  · rw [setAt_withSet_of_ne _ _ (apart 3 1 (by decide) (by decide) (by decide)),
      setAt_withSet_of_ne _ _ (position 3 (by decide) (by decide))]
    simp [RingState.setAt, initialRingState]

/-- U3, the read before the fork: with the fork epoch at `F`, the active indices of every epoch
before `F` are empty (r585). -/
theorem upgradeAttestingSets_before_fork {config : Config} {rc : RingConfig}
    {post : BeaconState preset .pq} {s' : RingState preset}
    (ok : upgradeAttestingSets config rc post = .ok s')
    (forkEpoch : post.forkVersions.epoch = getCurrentEpoch post) {e : Epoch}
    (early : e < getCurrentEpoch post) :
    getActiveValidatorIndices s' e = .ok [] := by
  have beacon := (upgradeAttestingSets_shape ok).1
  have before : e < s'.beacon.forkVersions.epoch := by rw [beacon, forkEpoch]; exact early
  simp [getActiveValidatorIndices, getAttestingSet, before, AttestingSet.empty, bind,
    Except.bind, pure, Except.pure]

/-! ## The first update after the upgrade (burst, r570 item 2) -/

/-! ## The entrant loop -/

/-- The effective balance, in `Nat`, of the members of a core outside a base set. -/
private def addedBalance (s : RingState preset) (base core : List ValidatorIndex) : Nat :=
  ((core.filter (fun x => !base.contains x)).map fun x => (effectiveBalanceOf s x).toNat).sum

/-- A validator is in the core, or a member outside the base has more effective balance. -/
private def Witnessed (s : RingState preset) (base core : List ValidatorIndex)
    (i : ValidatorIndex) : Prop :=
  i ∈ core ∨ ∃ j ∈ core, j ∉ base ∧ effectiveBalanceOf s i < effectiveBalanceOf s j

private theorem addedBalance_erase (s : RingState preset) (base core : List ValidatorIndex)
    (m : ValidatorIndex) : addedBalance s base (core.erase m) ≤ addedBalance s base core := by
  by_cases member : m ∈ core
  · -- The core is the erased one with `m` in front.
    have perm := ((List.perm_cons_erase member).filter (fun x => !base.contains x)).map
      (fun x => (effectiveBalanceOf s x).toNat)
    unfold addedBalance
    rw [perm.sum_nat, List.filter_cons]
    split <;> simp
  · rw [List.erase_of_not_mem member]
    exact Nat.le_refl _

private theorem addedBalance_insert (s : RingState preset) (base core : List ValidatorIndex)
    (x : ValidatorIndex) :
    addedBalance s base (core.insert x) ≤
      addedBalance s base core + (effectiveBalanceOf s x).toNat := by
  unfold addedBalance List.insert
  split
  · omega
  · simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.sum_cons]
      omega
    · simp

/-- One entry of `admitEntrants`: the entrant takes a free place, or replaces the smallest core
validator, which has less effective balance. -/
private theorem enter_step {config : Config} {s : RingState preset}
    {base core core' : List ValidatorIndex} {x : ValidatorIndex}
    (can : canEnterCore config s core x = .ok true)
    (ok : enterCore config s core x = .ok core') (fresh : x ∉ base) :
    addedBalance s base core' ≤ addedBalance s base core + (effectiveBalanceOf s x).toNat ∧
      (∀ i, Witnessed s base core i → Witnessed s base core' i) ∧ x ∈ core' := by
  unfold enterCore at ok
  unfold canEnterCore at can
  by_cases full : config.MAX_ACTIVE_VALIDATORS.toNat ≤ core.length
  · have notFree : ¬ core.length < config.MAX_ACTIVE_VALIDATORS.toNat := by omega
    simp only [full, notFree, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok can
    split at ok
    · cases ok
    rename_i m mOk
    rw [mOk] at can
    simp only [Except.ok.injEq, decide_eq_true_eq] at ok can
    subst ok
    refine ⟨Nat.le_trans (addedBalance_insert _ _ _ _)
      (Nat.add_le_add_right (addedBalance_erase _ _ _ _) _), ?_, List.mem_insert_self⟩
    intro i held
    rcases held with inCore | ⟨j, inCore, outside, less⟩
    · by_cases same : i = m
      · subst same
        exact .inr ⟨x, List.mem_insert_self, fresh, can⟩
      · exact .inl (List.mem_insert_of_mem (List.mem_erase_of_ne same |>.mpr inCore))
    · by_cases same : j = m
      · subst same
        exact .inr ⟨x, List.mem_insert_self, fresh, UInt64.lt_trans less can⟩
      · exact .inr ⟨j, List.mem_insert_of_mem (List.mem_erase_of_ne same |>.mpr inCore),
          outside, less⟩
  · simp only [full, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at ok
    subst ok
    refine ⟨addedBalance_insert _ _ _ _, ?_, List.mem_insert_self⟩
    intro i held
    rcases held with inCore | ⟨j, inCore, outside, less⟩
    · exact .inl (List.mem_insert_of_mem inCore)
    · exact .inr ⟨j, List.mem_insert_of_mem inCore, outside, less⟩

/-- The entrant loop adds at most its budget of effective balance from outside the base, and a
validator that was in the core stays there or is outranked by a member from outside the base. -/
private theorem admitEntrants_spec {config : Config} {s : RingState preset}
    {base : List ValidatorIndex} :
    ∀ (entrants core : List ValidatorIndex) (budget : Gwei) {core' : List ValidatorIndex}
      {waiting : Option Gwei}, (∀ x ∈ entrants, x ∉ base) →
      admitEntrants config s core entrants budget = .ok (core', waiting) →
      addedBalance s base core' ≤ addedBalance s base core + budget.toNat ∧
        ∀ i, Witnessed s base core i → Witnessed s base core' i
  | [], core, budget, core', waiting, _, ok => by
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact ⟨Nat.le_add_right _ _, fun _ held => held⟩
  | x :: rest, core, budget, core', waiting, fresh, ok => by
    simp only [admitEntrants, bind, Except.bind] at ok
    split at ok
    · cases ok
    rename_i can canOk
    cases can
    · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at ok
      obtain ⟨rfl, -⟩ := ok
      exact ⟨Nat.le_add_right _ _, fun _ held => held⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    by_cases short : budget < effectiveBalanceOf s x
    · simp only [short, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, -⟩ := ok
      exact ⟨Nat.le_add_right _ _, fun _ held => held⟩
    simp only [short, ↓reduceIte] at ok
    split at ok
    · cases ok
    rename_i entered enteredOk
    obtain ⟨added, kept, -⟩ :=
      enter_step canOk enteredOk (fresh x (List.mem_cons_self ..))
    obtain ⟨restAdded, restKept⟩ :=
      admitEntrants_spec rest entered _ (fun y member => fresh y (List.mem_cons_of_mem _ member))
        ok
    have room : (budget - effectiveBalanceOf s x).toNat =
        budget.toNat - (effectiveBalanceOf s x).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp short)
    have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp short)
    refine ⟨?_, fun i held => restKept i (kept i held)⟩
    rw [room] at restAdded
    omega

/-- Burst: when the first update after the upgrade fixes the set of `F + 2` from the core of
`F + 1`, the effective balance it adds to the core is at most one entry budget, and each core
member it removes left the candidates of `F + 2` or was displaced by an entrant with more
effective balance.

The budget is `core_entry_balance` plus the core entry churn limit, as `updateCore` reads it.
`MIN_SEED_LOOKAHEAD = 1` makes the update at epoch `F` fix `F + 2`. -/
theorem first_update_burst {config : Config} {rc : RingConfig} {s s' : RingState preset}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (ok : processAttestingSetUpdate config rc s = .ok s') {churn : Gwei}
    (churnOk : getCoreEntryChurnLimit config s = .ok churn)
    {before : AttestingSet}
    (beforeOk : getAttestingSet s (getCurrentEpoch s.beacon + 1) = .ok before) :
    let e := getCurrentEpoch s.beacon + 2
    let after := (s'.setAt e).core
    ((after.filter (!before.core.contains ·)).map
        (fun i => (effectiveBalanceOf s i).toNat)).sum ≤
        s.coreEntryBalance.toNat + churn.toNat ∧
      ∀ i ∈ before.core, i ∉ after →
        isAttestingCandidate s i e = false ∨ i ∉ registeredIndices s ∨
          ∃ j ∈ after, j ∉ before.core ∧ effectiveBalanceOf s i < effectiveBalanceOf s j := by
  intro e after
  unfold processAttestingSetUpdate at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i epoch epochOk
  split at ok
  · cases ok
  rename_i pair pairOk
  obtain ⟨s1, core⟩ := pair
  split at ok
  · cases ok
  rename_i set setOk
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  unfold updateCore at pairOk
  simp only [bind, Except.bind] at pairOk
  repeat' (split at pairOk; · cases pairOk)
  rename_i _ prevEpoch prevEpochOk _ previous previousOk _ churn' churn'Ok _ budget budgetOk
    _ result resultOk
  obtain ⟨core', waiting⟩ := result
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at pairOk
  obtain ⟨rfl, rfl⟩ := pairOk
  -- The update fixes `current + 2`, and reads the core of `current + 1`.
  have epochEq : epoch = getCurrentEpoch s.beacon + 2 := by
    have inner := Base.mapError_ok_iff.mp epochOk
    split at inner
    · cases inner
    rename_i middle middleOk
    have first := Uint64.addChecked_ok_iff.mp middleOk
    have second := Uint64.addChecked_ok_iff.mp inner
    rw [lookahead] at first
    apply UInt64.toNat_inj.mp
    rw [second.2, first.2, UInt64.toNat_add]
    have := first.1
    simp only [UInt64.toNat_one] at first second ⊢
    change _ = (_ + 2) % 2 ^ 64
    omega
  subst epochEq
  have prevEq : prevEpoch = getCurrentEpoch s.beacon + 1 := by
    have sub := Base.mapError_ok_iff.mp prevEpochOk
    unfold Uint64.subChecked at sub
    split at sub
    · rename_i le
      simp only [Except.ok.injEq] at sub
      subst sub
      apply UInt64.toNat_inj.mp
      have := UInt64.le_iff_toNat_le.mp le
      have two : (2 : UInt64).toNat = 2 := rfl
      rw [UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_add, UInt64.toNat_add]
      simp only [UInt64.toNat_one, two] at this ⊢
      change _ - 1 = (_ + 1) % 2 ^ 64
      have small := (getCurrentEpoch s.beacon + 2).toNat_lt
      rw [UInt64.toNat_add] at this small
      change 1 ≤ (_ + 2) % 2 ^ 64 at this
      change (_ + 2) % 2 ^ 64 < 2 ^ 64 at small
      omega
    · cases sub
  subst prevEq
  rw [beforeOk, Except.ok.injEq] at previousOk
  subst previousOk
  rw [churnOk, Except.ok.injEq] at churn'Ok
  subst churn'Ok
  have budgetNat := (Uint64.addChecked_ok_iff.mp (Base.mapError_ok_iff.mp budgetOk)).2
  obtain ⟨orbit, count, -, -, rfl⟩ := computeAttestingSet_spec setOk
  have afterEq : after = core'.mergeSort (· ≤ ·) := by
    show ((s.withSet _ _).setAt _).core = _
    rw [setAt_withSet_self]
  -- The entrants are candidates outside the kept core, so outside the core of `current + 1`.
  let candidates := getAttestingCandidates s (getCurrentEpoch s.beacon + 2)
  let core0 := (before.core.filter (candidates.contains ·)).dedup
  have fresh : ∀ x ∈ getCoreEntrants s core0 candidates, x ∉ before.core := by
    intro x member old
    unfold getCoreEntrants at member
    obtain ⟨candidate, outside⟩ := List.mem_filter.mp (List.mem_mergeSort.mp member)
    have inCore0 : x ∈ core0 :=
      List.mem_dedup.mpr (List.mem_filter.mpr ⟨old, by simpa using candidate⟩)
    simp [inCore0] at outside
  obtain ⟨added, kept⟩ := admitEntrants_spec (base := before.core) _ _ _ fresh resultOk
  -- The kept core is inside the core of `current + 1`, so it adds nothing.
  have none : addedBalance s before.core core0 = 0 := by
    unfold addedBalance
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro x member
      have := (List.mem_filter.mp (List.mem_dedup.mp member)).1
      simpa using this
  have perm := (((List.mergeSort_perm core' (fun a b => decide (a ≤ b))).filter
    (fun x => !before.core.contains x)).map (fun x => (effectiveBalanceOf s x).toNat))
  refine ⟨?_, fun i old gone => ?_⟩
  · rw [afterEq, perm.sum_nat]
    change addedBalance s before.core core' ≤ _
    simp only [core0, candidates] at none
    omega
  · rw [afterEq] at gone
    by_cases candidate : i ∈ candidates
    · -- A kept member stays, or an entrant with more effective balance outranks it.
      have inCore0 : i ∈ core0 := List.mem_dedup.mpr (List.mem_filter.mpr
        ⟨old, by simpa using candidate⟩)
      rcases kept i (.inl inCore0) with stays | ⟨j, inCore, outside, less⟩
      · exact absurd (List.mem_mergeSort.mpr stays) gone
      · exact .inr (.inr ⟨j, by rw [afterEq]; exact List.mem_mergeSort.mpr inCore, outside,
          less⟩)
    · -- Otherwise it is no longer a candidate.
      unfold candidates getAttestingCandidates at candidate
      rw [List.mem_filter, not_and] at candidate
      by_cases registered : i ∈ registeredIndices s
      · exact .inl (by simpa using candidate registered)
      · exact .inr (.inl registered)

/-! ## No duplicates in the orbit (M5) -/

/-- M5: when the registered indices have no duplicates, neither has the orbit of the update. -/
theorem processAttestingSetUpdate_orbit_nodup {config : Config} {rc : RingConfig}
    {s s' : RingState preset} (ok : processAttestingSetUpdate config rc s = .ok s')
    (distinct : (registeredIndices s).Nodup) :
    (s'.setAt (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD + 1)).orbit.Nodup := by
  unfold processAttestingSetUpdate at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i epoch epochOk
  split at ok
  · cases ok
  rename_i pair pairOk
  obtain ⟨s1, core⟩ := pair
  split at ok
  · cases ok
  rename_i set setOk
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  -- The written epoch is the sum, which does not overflow.
  have epochEq : epoch = getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD + 1 := by
    have inner := Base.mapError_ok_iff.mp epochOk
    split at inner
    · cases inner
    rename_i middle middleOk
    have first := Uint64.addChecked_ok_iff.mp middleOk
    have second := Uint64.addChecked_ok_iff.mp inner
    apply UInt64.toNat_inj.mp
    rw [second.2, UInt64.toNat_add, UInt64.toNat_add, first.2, UInt64.toNat_one]
    rw [UInt64.toNat_one] at second
    omega
  subst epochEq
  rw [setAt_withSet_self]
  obtain ⟨orbit, count, orbitOk, -, rfl⟩ := computeAttestingSet_spec setOk
  exact computeOrbit_nodup orbitOk ((distinct.filter _).filter _)

/-- M5 at the upgrade. -/
theorem computeUpgradeAttestingSet_orbit_nodup {config : Config} {rc : RingConfig}
    {s : RingState preset} {e : Epoch} {set : AttestingSet}
    (ok : computeUpgradeAttestingSet config rc s e = .ok set)
    (distinct : (registeredIndices s).Nodup) : set.orbit.Nodup := by
  obtain ⟨orbit, count, orbitOk, -, rfl⟩ := computeAttestingSet_spec ok
  exact computeOrbit_nodup orbitOk ((distinct.filter _).filter _)

end EthLib.Consensus.Ring.UpgradeSets
