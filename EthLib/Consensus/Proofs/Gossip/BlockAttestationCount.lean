module

public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.ShufflePermutation
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.Operations

/-!
# Proofs: one signature for each set bit of a processed attestation

Take a state whose attesting sets repeat no validator (`AttestingSetsNodup`).

From PQ, take an attestation that the operations step accepts at that state.

It carries one XMSS signature for each set aggregation bit.

The step checks one signature for each attesting index, and the indices are a set (`sortedSet`).

Without repeats the set has one index for each set bit.

This is because the committees of one slot are disjoint slices of one shuffle of the attesting set.

The proof uses only the cuts that succeed.

So it needs no bound on the registry and no fit of the whole epoch in 64 bits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- A list without repeats has as many indices as its set. -/
theorem length_sortedSet_of_nodup {indices : List ValidatorIndex} (nodup : indices.Nodup) :
    (sortedSet indices).length = indices.length :=
  ((List.perm_ext_iff_of_nodup ((sortedSet_sorted indices).imp UInt64.ne_of_lt) nodup).mpr
    fun _ => mem_sortedSet).length_eq

/-- The committee indices of a bitvector of at most `2^64` bits increase strictly. -/
private theorem filterMap_zipIdx_sorted {F : Bool × Nat → Option CommitteeIndex}
    (hF : ∀ bit position, F (bit, position) = if bit then some position.toUInt64 else none) :
    ∀ (bits : List Bool) (start : Nat), start + bits.length ≤ 2 ^ 64 →
      ((bits.zipIdx start).filterMap F).Pairwise (· < ·) ∧
        ∀ index ∈ (bits.zipIdx start).filterMap F, start ≤ index.toNat
  | [], _, _ => by simp
  | bit :: rest, start, fits => by
    simp only [List.length_cons] at fits
    obtain ⟨sorted, above⟩ := filterMap_zipIdx_sorted hF rest (start + 1) (by omega)
    have read : start.toUInt64.toNat = start := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [List.zipIdx_cons, List.filterMap_cons, hF]
    cases bit
    · rw [show (if false = true then some start.toUInt64 else none) = none from rfl]
      exact ⟨sorted, fun index mem => Nat.le_of_succ_le (above index mem)⟩
    · rw [show (if true = true then some start.toUInt64 else none) = some start.toUInt64 from rfl]
      simp only [List.pairwise_cons, List.mem_cons]
      refine ⟨⟨fun index mem => UInt64.lt_iff_toNat_lt.mpr (by rw [read]; exact above index mem),
        sorted⟩, ?_⟩
      rintro index (rfl | mem)
      · exact Nat.le_of_eq read.symm
      · exact Nat.le_of_succ_le (above index mem)

/-- The committee indices of a bitvector of at most `2^64` bits increase strictly. -/
theorem getCommitteeIndices_sorted {n : Nat} (small : n ≤ 2 ^ 64) (bits : Bitvector n) :
    (getCommitteeIndices bits).Pairwise (· < ·) := by
  unfold getCommitteeIndices
  exact (filterMap_zipIdx_sorted (fun _ _ => rfl) bits.bits.toList 0 (by simpa using small)).1

/-- The member of the shuffle of an epoch at a position. -/
private def cutMember (preset : Preset) (active : Array ValidatorIndex) (seed : Bytes32)
    (position : Nat) : ValidatorIndex :=
  active.getD ((Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed active.size).getD
    position 0).toNat 0

/-- The first position of the shuffle that a committee of a slot reads. -/
private def cutStart (preset : Preset) (size : Nat) (slot : Slot) (perSlot : UInt64)
    (index : CommitteeIndex) : Nat :=
  size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + index.toNat) /
    (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat)

/-- A cut committee lists the members at its positions, which stay below the number of indices. -/
private theorem shuffledCommittee_toList {indices : Array ValidatorIndex} {shuffled : Array UInt64}
    {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : shuffledCommittee indices shuffled index count = .ok committee) :
    ∃ start stop, start = indices.size * index.toNat / count.toNat ∧
      stop = indices.size * (index.toNat + 1) / count.toNat ∧
      committee.toList = (List.range (stop - start)).map (fun i =>
        indices.getD (shuffled.getD (start + i) 0).toNat 0) ∧
      (start < stop → stop ≤ indices.size) := by
  obtain ⟨-, -, -, inside, size, each⟩ := shuffledCommittee_eq_ok_iff.mp computed
  change committee.size = indices.size * (index.toNat + 1) / count.toNat -
    indices.size * index.toNat / count.toNat at size
  refine ⟨_, _, rfl, rfl, ?_, fun lt => ?_⟩
  · -- Each member is the index at the shuffled position that it reads.
    apply List.ext_getElem (by simp [size])
    intro i hi _
    obtain ⟨position, read, member⟩ := each i (by simpa using hi)
    simp [read, member]
  · -- A committee with a member has an index below the count, so its range ends in the list.
    have below := UInt64.lt_iff_toNat_lt.mp (inside (by omega))
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ below)

/-- A committee cut by `computeCommittee` is cut from the shuffle of all its indices.

The cut itself bounds the number of indices below `2^64`. -/
private theorem computeCommittee_cut {indices : Array ValidatorIndex} {seed : Bytes32}
    {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : computeCommittee preset indices seed index count = .ok committee) :
    shuffledCommittee indices
      (Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size) index count =
        .ok committee := by
  unfold computeCommittee at computed
  dsimp only at computed
  split at computed
  · obtain ⟨shuffled, permOk, cut⟩ := bind_ok_iff.mp computed
    have small : indices.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        (fits_of_shuffledCommittee cut)
    obtain ⟨-, -, rfl⟩ := computeShuffledPermutation_ok permOk
    rwa [UInt64.toNat_ofNat_of_lt' small] at cut
  · -- A committee that reads no position has no member, over any shuffle.
    rw [pure_bind] at computed
    obtain ⟨nonzero, below, fits, inside, size, each⟩ := shuffledCommittee_eq_ok_iff.mp computed
    have empty : committee.size = 0 := by
      rcases Nat.eq_zero_or_pos committee.size with none | some
      · exact none
      · obtain ⟨_, read, -⟩ := each 0 some
        simp at read
    exact shuffledCommittee_eq_ok_iff.mpr
      ⟨nonzero, below, fits, inside, size, fun i hi => absurd hi (by omega)⟩

/-- The attesters of a committee listed by positions are the members whose bit is set. -/
private theorem filterMap_zipIdx_map_range {bits : Array Bool} {offset : Nat}
    {f : Nat → ValidatorIndex} {G : ValidatorIndex × Nat → Option ValidatorIndex}
    (hG : ∀ member position,
      G (member, position) = if bits.getD (offset + position) false then some member else none) :
    ∀ n, ((List.range n).map f).zipIdx.filterMap G =
      ((List.range n).filter fun i => bits.getD (offset + i) false).map f
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.filterMap_append,
      filterMap_zipIdx_map_range hG n, List.filter_append, List.map_append]
    by_cases bit : bits.getD (offset + n) false = true <;>
      simp [hG, bit, -Array.getD_eq_getD_getElem?]

/-- The attesters of a committee listed by positions are the members whose bit is set. -/
private theorem committeeAttesters_of_range {bits : Array Bool} {offset n : Nat}
    {f : Nat → ValidatorIndex} {committee : Array ValidatorIndex}
    {attesters : List ValidatorIndex} (shape : committee.toList = (List.range n).map f)
    (computed : committeeAttesters bits offset committee = .ok attesters) :
    attesters = ((List.range n).filter fun i => bits.getD (offset + i) false).map f := by
  obtain ⟨-, rfl⟩ := committeeAttesters_eq_ok_iff.mp computed
  rw [shape]
  exact filterMap_zipIdx_map_range (fun _ _ => rfl) n

/-- The walk over the committees of an attestation, from an offset.

Its attesters are the members at increasing positions of one shuffle, one for each set bit.

Each committee starts at or after `lo`, and the committees come in increasing order. -/
private theorem committees_walk {state : BeaconState preset fork} {data : AttestationData}
    {bits : Array Bool} {seed : Bytes32} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (seedOk :
      getSeed state (computeEpochAtSlot preset data.slot) DOMAIN_BEACON_ATTESTER = .ok seed)
    (shuffleOk :
      attesterShuffle state (computeEpochAtSlot preset data.slot) = .ok (active, shuffled)) :
    ∀ (committees : List CommitteeIndex) (offset lo size : Nat) (attesters : List ValidatorIndex),
      committees.Pairwise (· < ·) →
      (∀ index ∈ committees, lo ≤ cutStart preset
        (getActiveValidatorIndices state (computeEpochAtSlot preset data.slot)).length data.slot
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset data.slot)) index) →
      attestationCommitteesSize state data bits committees offset = .ok size →
      committeesAttestersOf preset data.slot bits
          (getCommitteeCountPerSlot state (computeEpochAtSlot preset data.slot)) active shuffled
          committees offset = .ok attesters →
      offset ≤ size ∧
        attesters.length =
          (List.range' offset (size - offset)).countP (fun j => bits.getD j false) ∧
        ∃ positions : List Nat,
          attesters = positions.map (cutMember preset
            (getActiveValidatorIndices state (computeEpochAtSlot preset data.slot)).toArray seed) ∧
          positions.Pairwise (· < ·) ∧
          ∀ k ∈ positions, lo ≤ k ∧
            k < (getActiveValidatorIndices state (computeEpochAtSlot preset data.slot)).length := by
  intro committees
  induction committees with
  | nil =>
    intro offset lo size attesters _ _ sized listed
    rw [attestationCommitteesSize_nil] at sized
    cases sized
    cases listed
    exact ⟨Nat.le_refl _, by simp, [], rfl, List.Pairwise.nil, by simp⟩
  | cons index rest ih =>
    intro offset lo size attesters sorted starts sized listed
    -- The size walk checks the index, cuts the committee and reads its attesters.
    rw [attestationCommitteesSize_cons] at sized
    obtain ⟨count, countOk, sized⟩ := bind_ok_iff.mp sized
    rw [getCommitteeCountPerSlotChecked_ok (liftAccessor_ok.mp countOk)] at sized
    obtain ⟨-, sized⟩ := bind_unit_ok_iff.mp sized
    obtain ⟨committee, committeeOk, sized⟩ := bind_ok_iff.mp sized
    obtain ⟨here, hereOk, sized⟩ := bind_ok_iff.mp sized
    obtain ⟨-, sized⟩ := bind_unit_ok_iff.mp sized
    replace committeeOk := liftAccessor_ok.mp committeeOk
    replace hereOk := liftAccessor_ok.mp hereOk
    -- The attester walk cuts the same committee and reads the same attesters.
    rw [committeesAttestersOf_cons_of_attesterShuffle shuffleOk] at listed
    obtain ⟨committee', committee'Ok, listed⟩ := bind_ok_iff.mp listed
    rw [committeeOk] at committee'Ok
    cases committee'Ok
    obtain ⟨here', here'Ok, listed⟩ := bind_ok_iff.mp listed
    rw [hereOk] at here'Ok
    cases here'Ok
    obtain ⟨later, laterOk, listed⟩ := bind_ok_iff.mp listed
    simp only [pure, Except.pure, Except.ok.injEq] at listed
    subst listed
    -- The committee is the slice of the shuffle between its two bounds.
    obtain ⟨seed', position, total, seed'Ok, positionEq, totalEq, computeOk⟩ :=
      getBeaconCommittee_ok committeeOk
    obtain rfl : seed' = seed := Except.ok.inj (seed'Ok.symm.trans seedOk)
    obtain ⟨start, stop, hstart, hstop, shape, bound⟩ :=
      shuffledCommittee_toList (computeCommittee_cut computeOk)
    simp only [List.size_toArray] at hstart hstop bound
    rw [positionEq, totalEq] at hstart hstop
    have startEq : cutStart preset
        (getActiveValidatorIndices state (computeEpochAtSlot preset data.slot)).length data.slot
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset data.slot)) index = start := by
      unfold cutStart
      rw [hstart]
    have startLe : start ≤ stop := by
      rw [hstart, hstop]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have sizeEq : committee.size = stop - start := by
      rw [← Array.length_toList, shape, List.length_map, List.length_range]
    have hereEq := committeeAttesters_of_range shape hereOk
    obtain ⟨first, restSorted⟩ := List.pairwise_cons.mp sorted
    have laterStarts : ∀ c ∈ rest, stop ≤ cutStart preset
        (getActiveValidatorIndices state (computeEpochAtSlot preset data.slot)).length data.slot
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset data.slot)) c := by
      intro c mem
      have lt := UInt64.lt_iff_toNat_lt.mp (first c mem)
      unfold cutStart
      rw [hstop]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨offsetLe, lengthEq, positions, laterEq, positionsSorted, positionsBound⟩ :=
      ih (offset + committee.size) stop size later restSorted laterStarts sized laterOk
    refine ⟨Nat.le_trans (Nat.le_add_right _ _) offsetLe, ?_, ?_⟩
    · -- The bits of this committee, then those of the later ones.
      have hereLength : here.length =
          (List.range' offset (stop - start)).countP (fun j => bits.getD j false) := by
        rw [hereEq, List.length_map, ← List.countP_eq_length_filter, List.range'_eq_map_range,
          List.countP_map]
        rfl
      have split : size - offset = (stop - start) + (size - (offset + (stop - start))) := by
        rw [sizeEq] at offsetLe
        omega
      rw [List.length_append, hereLength, lengthEq, sizeEq, split, ← List.range'_append_1,
        List.countP_append]
    · -- The positions of this committee lie in `[start, stop)`, before those of the later ones.
      refine ⟨((List.range (stop - start)).filter fun i => bits.getD (offset + i) false).map
          (start + ·) ++ positions, ?_, ?_, ?_⟩
      · rw [List.map_append, ← laterEq, hereEq, List.map_map]
        rfl
      · refine List.pairwise_append.mpr ⟨?_, positionsSorted, ?_⟩
        · exact List.pairwise_map.mpr ((List.pairwise_lt_range.sublist List.filter_sublist).imp
            fun lt => Nat.add_lt_add_left lt _)
        · intro a aMem b bMem
          obtain ⟨i, iMem, rfl⟩ := List.mem_map.mp aMem
          have iLt := List.mem_range.mp (List.mem_filter.mp iMem).1
          have := (positionsBound b bMem).1
          omega
      · intro k mem
        rcases List.mem_append.mp mem with here | later
        · obtain ⟨i, iMem, rfl⟩ := List.mem_map.mp here
          have iLt := List.mem_range.mp (List.mem_filter.mp iMem).1
          have startBound := starts index (List.mem_cons_self ..)
          rw [startEq] at startBound
          have stopLe := bound (by omega)
          exact ⟨by omega, by omega⟩
        · have startBound := starts index (List.mem_cons_self ..)
          rw [startEq] at startBound
          have := positionsBound k later
          exact ⟨by omega, this.2⟩

/-- A map without repeats over the positions below `n` reads distinct values at distinct positions. -/
private theorem inj_of_nodup_map {f : Nat → ValidatorIndex} {n : Nat}
    (nodup : ((List.range n).map f).Nodup) {x y : Nat} (xLt : x < n) (yLt : y < n)
    (same : f x = f y) : x = y := by
  rw [List.Nodup, List.pairwise_map] at nodup
  have key : ∀ a b, a < b → b < n → f a ≠ f b := by
    intro a b ab bn
    have := List.pairwise_iff_getElem.mp nodup a b (by rw [List.length_range]; omega)
      (by rw [List.length_range]; omega) ab
    simpa using this
  rcases Nat.lt_trichotomy x y with lt | eq | gt
  · exact absurd same (key x y lt yLt)
  · exact eq
  · exact absurd same.symm (key y x gt xLt)

/-- The count of set bits is the count over their positions. -/
private theorem count_true_eq (bits : Array Bool) :
    bits.count true = (List.range' 0 bits.size).countP (fun j => bits.getD j false) := by
  have listed : bits.toList = (List.range bits.size).map (fun j => bits.getD j false) := by
    apply List.ext_getElem (by simp)
    intro i h _
    simp only [Array.length_toList] at h
    simp [h]
  rw [← Array.count_toList, listed, ← List.range_eq_range', List.count_eq_countP,
    List.countP_map]
  simp [Function.comp_def]

/-- Committees that pass the size check, at least one of them, have a shuffle of their epoch.

The check wants an attester in the first committee, so that committee has a member. -/
private theorem attesterShuffle_ok_of_committeesSize {state : BeaconState preset fork}
    {data : AttestationData} {bits : Array Bool} {committees : List CommitteeIndex}
    {offset size : Nat} (some : committees ≠ [])
    (sized : attestationCommitteesSize state data bits committees offset = .ok size) :
    ∃ active shuffled,
      attesterShuffle state (computeEpochAtSlot preset data.slot) = .ok (active, shuffled) := by
  cases committees with
  | nil => exact absurd rfl some
  | cons index rest =>
    rw [attestationCommitteesSize_cons] at sized
    obtain ⟨_, -, sized⟩ := bind_ok_iff.mp sized
    obtain ⟨-, sized⟩ := bind_unit_ok_iff.mp sized
    obtain ⟨committee, committeeOk, sized⟩ := bind_ok_iff.mp sized
    obtain ⟨here, hereOk, sized⟩ := bind_ok_iff.mp sized
    obtain ⟨attended, -⟩ := bind_unit_ok_iff.mp sized
    have present := ensure_ok_iff.mp attended
    obtain ⟨attester, listed⟩ := List.exists_mem_of_ne_nil here (by simpa using present)
    have member := mem_of_committeeAttesters (liftAccessor_ok.mp hereOk) listed
    exact attesterShuffle_ok_of_getBeaconCommittee (liftAccessor_ok.mp committeeOk)
      (Array.size_pos_of_mem member)

/-- From PQ, take a state whose attesting sets repeat no validator.

An attestation that passes the committee check then has one attesting index for each set bit. -/
theorem length_getAttestingIndices_of_nodup (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {attesters : List ValidatorIndex}
    (nodup : AttestingSetsNodup state)
    (checked : checkAttestationCommittees state attestation = .ok ())
    (computed : getAttestingIndices state attestation = .ok attesters) :
    attesters.length = attestation.aggregationBits.bits.count true := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  simp only [checkAttestationCommittees, electra, ↓reduceDIte] at checked
  obtain ⟨size, sizeOk, sizeEq⟩ : ∃ size, attestationCommitteesSize state attestation.data
      attestation.aggregationBits.bits
      (getCommitteeIndices (attestation.committeeBits electra)) 0 = .ok size ∧
      attestation.aggregationBits.bits.size = size := by
    split at checked <;>
    · obtain ⟨size, sizeOk, sized⟩ := bind_ok_iff.mp (bind_unit_ok_iff.mp checked).2
      exact ⟨size, sizeOk, ensure_ok_iff.mp sized⟩
  by_cases empty : getCommitteeIndices (attestation.committeeBits electra) = []
  · -- No committee: no index, and no bit.
    rw [empty, attestationCommitteesSize_nil] at sizeOk
    cases sizeOk
    unfold getAttestingIndices at computed
    have named : ∃ e : .pectra ≤ fork, getCommitteeIndices (attestation.committeeBits e) = [] :=
      ⟨electra, empty⟩
    simp only [named, ↓reduceIte] at computed
    cases computed
    rw [count_true_eq, sizeEq]
    rfl
  -- The check wants an attester in the first committee, so the shuffle of the epoch has a value.
  obtain ⟨active, shuffled, shuffleOk⟩ := attesterShuffle_ok_of_committeesSize empty sizeOk
  obtain ⟨seed, seedOk, -, -⟩ := attesterShuffle_ok shuffleOk
  rw [getAttestingIndices_of_attesterShuffle shuffleOk] at computed
  unfold attestingIndicesOf at computed
  simp only [electra, ↓reduceDIte] at computed
  obtain ⟨listed, listedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨-, lengthEq, positions, listedEq, positionsSorted, positionsBound⟩ :=
    committees_walk seedOk shuffleOk _ 0 0 size listed
      (getCommitteeIndices_sorted (Nat.le_of_lt (UInt64.toNat_lt _)) _)
      (fun _ _ => Nat.zero_le _) sizeOk listedOk
  -- The shuffle of the attesting set reads each position below its size once.
  have small : (getActiveValidatorIndices state
      (computeEpochAtSlot preset attestation.data.slot)).length < 2 ^ 64 := by
    simp only [attesterShuffle, bind_ok_iff] at shuffleOk
    obtain ⟨_, _, indices, indicesOk, rest⟩ := shuffleOk
    simp only [liftArith, mapError_ok_iff] at rest
    obtain ⟨count, countOk, -⟩ := rest
    have same := getActiveValidatorIndicesChecked_ok indicesOk
    subst same
    have lt := (ofNatChecked_ok_iff.mp countOk).1
    simp only [List.size_toArray] at lt
    exact lt
  have activeNodup : (getActiveValidatorIndices state
      (computeEpochAtSlot preset attestation.data.slot)).Nodup :=
    (getActiveValidatorIndices_sorted_pq pq nodup
      (computeEpochAtSlot preset attestation.data.slot)).imp UInt64.ne_of_lt
  have shuffledNodup : ((List.range (getActiveValidatorIndices state
      (computeEpochAtSlot preset attestation.data.slot)).toArray.size).map
        (cutMember preset (getActiveValidatorIndices state
          (computeEpochAtSlot preset attestation.data.slot)).toArray seed)).Nodup :=
    (Shuffle.shuffledIndices_perm preset seed (by simpa using small)).nodup_iff.mpr
      (by simpa using activeNodup)
  have listedNodup : listed.Nodup := by
    rw [listedEq, List.Nodup, List.pairwise_map]
    exact positionsSorted.imp_of_mem fun xMem yMem lt same =>
      Nat.ne_of_lt lt (inj_of_nodup_map shuffledNodup
        (by simpa using (positionsBound _ xMem).2) (by simpa using (positionsBound _ yMem).2) same)
  rw [length_sortedSet_of_nodup listedNodup, lengthEq, count_true_eq, sizeEq]
  rfl

/-- From PQ, let the operations step accept an attestation.

Let the attesting sets of the state that it reads repeat no validator.

Then the attestation has one signature for each set bit. -/
theorem xmss_size_eq_count_of_processAttestation (pq : .pq ≤ fork) {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork} (nodup : AttestingSetsNodup state)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    (attestation.signature.xmss pq).data.size = attestation.aggregationBits.bits.count true := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨⟨-, -, -, -, checked⟩, -, indexed, -, -, -, -, -, -, -, indexedOk, valid, -⟩ :=
    processAttestationAltair_eq_ok_iff.mp computed
  obtain ⟨attesters, attestersOk, data⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  -- The indexed form keeps the signatures of the attestation.
  have signatureEq : indexed.signature = attestation.signature := by
    simp only [getIndexedAttestation, indexedAttestationOf, bind, Except.bind] at indexedOk
    split at indexedOk
    · cases indexedOk
    split at indexedOk
    · cases indexedOk
      rfl
    · cases indexedOk
  rw [← signatureEq, isValidIndexedAttestation_xmss_size pq valid, data]
  simpa using length_getAttestingIndices_of_nodup pq nodup checked attestersOk

end EthLib.Consensus
