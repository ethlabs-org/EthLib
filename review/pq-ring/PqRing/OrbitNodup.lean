import PqRing.Model
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.ShufflePermutation
import EthLib.Consensus.Proofs.Accessors

/-!
# The orbit has no duplicates (M5, L8)

Row "Orbit has no duplicates" of `statements.md`, against `PqRing.Model`.

- The orbit draws distinct positions of one shuffle of the pool.
  So it repeats no index when the pool repeats none (`computeOrbit_nodup`).
- The pool is the candidates outside the core.
  The candidates are registry positions in increasing order.
  So they repeat none (`getAttestingCandidates_nodup`).
  No registration premise is needed: the old discharge through `RegistrationsAppend` is gone.
- The model converts a position with `Nat.toUInt64`, which wraps at `2^64`.
  The spec's Python integers do not wrap.
  So the lemmas take `RegistryIndexable` (`size ≤ 2^64`), the sharp condition.
  From Gloas the registry is a progressive list with no bound in its type.
  So the preset's `VALIDATOR_REGISTRY_LIMIT` bounds it only through `RegistryWithinLimit`.
  The `_of_within` forms take that instead (`RegistryWithinLimit.indexable`).
  A run from genesis gives `RegistryIndexable`.
  It does so by `(Run.invariant genesis.invariant run).registryIndexable`.
  EthLib's `getAttestingCandidates` converts with `ofNatChecked` and needs no premise.
-/

namespace EthLib.Consensus.Ring.OrbitNodup

open Base

variable {preset : Preset}

theorem setAt_withSet_self (s : RingState preset) (e : Epoch) (set : AttestingSet) :
    (s.withSet e set).setAt e = set := by
  simp [RingState.setAt, RingState.withSet]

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
      split at ok
      · simp only [Except.ok.injEq] at ok
        subst ok
        refine ⟨lt, ?_⟩
        have bound := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
          (seed := seed) (UInt64.lt_iff_toNat_lt.mp lt)
        exact UInt64.toNat_ofNat_of_lt' (by have := count.toNat_lt; change _ < 2 ^ 64; omega)
      · cases ok
    · cases ok
  · cases ok

/-- M5's core: when the pool has no duplicates, neither has the orbit.

The draws are distinct positions of one shuffle. -/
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

/-- Take positions from `n`, selected and converted once.

Assume that they all fit 64 bits and are each at least `n`.

Then they repeat none. -/
private theorem filterMap_zipIdx_nodup {α : Type} (p : α → Bool) :
    ∀ (l : List α) (n : ℕ), n + l.length ≤ 2 ^ 64 →
      ((l.zipIdx n).filterMap fun x => if p x.1 then some x.2.toUInt64 else none).Nodup ∧
      ∀ y ∈ (l.zipIdx n).filterMap (fun x => if p x.1 then some x.2.toUInt64 else none),
        n ≤ y.toNat
  | [], _, _ => by simp
  | a :: l, n, fits => by
    simp only [List.length_cons] at fits
    obtain ⟨nodup, low⟩ := filterMap_zipIdx_nodup p l (n + 1) (by omega)
    have lt : n < 2 ^ 64 := by omega
    have small : n.toUInt64.toNat = n := by
      simp [Nat.toUInt64_eq, Nat.mod_eq_of_lt lt]
    simp only [List.zipIdx_cons, List.filterMap_cons]
    by_cases chosen : p a = true
    · simp only [chosen, ↓reduceIte]
      refine ⟨List.nodup_cons.mpr ⟨fun mem => ?_, nodup⟩, fun y mem => ?_⟩
      · have := low _ mem
        omega
      · rcases List.mem_cons.mp mem with rfl | mem
        · omega
        · have := low y mem
          omega
    · simp only [chosen, Bool.false_eq_true, ↓reduceIte]
      exact ⟨nodup, fun y mem => by have := low y mem; omega⟩

/-- The candidates repeat no index, when every registry position fits 64 bits. -/
theorem getAttestingCandidates_nodup {s : RingState preset} {e : Epoch}
    (indexable : s.beacon.RegistryIndexable) : (getAttestingCandidates s e).Nodup := by
  unfold BeaconState.RegistryIndexable at indexable
  exact (filterMap_zipIdx_nodup (fun v => isActiveValidator v e && !v.slashed)
    s.beacon.validators.data.toList 0 (by simpa using indexable)).1

/-- What `computeAttestingSet` returns: the given core.

It also returns an orbit drawn from the candidates outside it. -/
theorem computeAttestingSet_orbit {rc : RingConfig} {s : RingState preset} {e : Epoch}
    {core candidates : List ValidatorIndex} {set : AttestingSet}
    (ok : computeAttestingSet rc s e core candidates = .ok set) :
    computeOrbit rc s e (candidates.filter (!core.contains ·)) = .ok set.orbit := by
  unfold computeAttestingSet at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i orbit orbitOk
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  exact orbitOk

theorem processAttestingSetUpdate_orbit_nodup {config : Config} {rc : RingConfig}
    {s s' : RingState preset} (ok : processAttestingSetUpdate config rc s = .ok s')
    (indexable : s.beacon.RegistryIndexable) :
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
  exact computeOrbit_nodup (computeAttestingSet_orbit setOk)
    ((getAttestingCandidates_nodup indexable).filter _)

/-- M5 at the upgrade. -/
theorem computeUpgradeAttestingSet_orbit_nodup {rc : RingConfig} {s : RingState preset}
    {e : Epoch} {set : AttestingSet} (ok : computeUpgradeAttestingSet rc s e = .ok set)
    (indexable : s.beacon.RegistryIndexable) : set.orbit.Nodup :=
  computeOrbit_nodup (computeAttestingSet_orbit ok)
    ((getAttestingCandidates_nodup indexable).filter _)

/-- M5 for the update, from a registry within the preset's limit. -/
theorem processAttestingSetUpdate_orbit_nodup_of_within {config : Config} {rc : RingConfig}
    {s s' : RingState preset} (ok : processAttestingSetUpdate config rc s = .ok s')
    (within : s.beacon.RegistryWithinLimit) :
    (s'.setAt (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD + 1)).orbit.Nodup :=
  processAttestingSetUpdate_orbit_nodup ok within.indexable

/-- M5 at the upgrade, from a registry within the preset's limit. -/
theorem computeUpgradeAttestingSet_orbit_nodup_of_within {rc : RingConfig}
    {s : RingState preset} {e : Epoch} {set : AttestingSet}
    (ok : computeUpgradeAttestingSet rc s e = .ok set)
    (within : s.beacon.RegistryWithinLimit) :
    set.orbit.Nodup :=
  computeUpgradeAttestingSet_orbit_nodup ok within.indexable

end EthLib.Consensus.Ring.OrbitNodup
