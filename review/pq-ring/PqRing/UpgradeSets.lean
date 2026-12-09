import PqRing.Model
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.ShufflePermutation

/-!
# STATEMENTS (proofs pending): the upgrade's attesting sets and the registration carry-over

Ring rows U1–U6 and M5 of L8 (#13 r554, r558, r570), against `PqRing.Model`, which translates
pq-cl `investigations/uniform-dynasties/orbit-structure.md` at a28d10b (":N" is a line of it).

**This file states the rows for review (GPT a5f9, r568, r570, r585).** U1, U2, U3 and U5 are
proved; the burst and M5 are still `sorry`.

- U1, U2, U5: the set that `computeUpgradeAttestingSet` returns for one epoch.
- U3: the slots of F+2 and F+3, which hold F−2 and F−1, stay empty (:82).
- Burst: the first update after the upgrade adds at most one entry budget to the core, and each
  removal is a validator that left the candidates or was displaced (:65, r570 item 2).
- M5: the orbit has no duplicates when the registered indices have none (r570 item 4).
- U4 and U6 wait for R1's merged state (r558): the model's upgrade has no key merge.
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
  sorry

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
