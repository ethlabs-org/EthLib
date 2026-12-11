module

public import EthLib.Consensus.Proofs.Transition.Totality.EpochElectra
public import EthLib.Consensus.Proofs.Transition.Totality.RunHypotheses
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.AttestingSetUpdate

/-!
# Proofs: from PQ, the epoch draws need `SLOTS_PER_EPOCH` candidates

From PQ the epoch transition draws, for the epoch `e + MIN_SEED_LOOKAHEAD + 1`, the proposers of each
slot from the candidates `pqProposerCandidates`, and the payload timeliness committee of each slot
from that slot's beacon committees. Those committees are cut from the attesting set that the same
transition writes, and every member of that set is a candidate.

A draw from an empty list throws `noCandidates`. So with no candidate the proposer draw fails, and
with fewer than `SLOTS_PER_EPOCH` candidates some slot has an empty committee and its payload draw
fails. With at least `SLOTS_PER_EPOCH` candidates neither list is empty, and whether a draw ends
depends only on the hashes, which a run assumes (`DrawsEnd`).

This file splits the draw premise of an epoch accordingly:
- `CandidatesFill`, the count of candidates, a fact about the registry;
- `EpochDrawsEndOfCandidates`, the draws ending once their lists are not empty, about the hashes.

`EpochDrawsEnd.of_candidates` gives the existing premise `EpochDrawsEnd` from the two, and
`processEpoch_error_of_no_candidates` shows that the count is needed: without a candidate the
epoch transition fails.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## The candidates stay fixed through the stages of an epoch -/

/-- The positions of a list that pass a test are the positions below its length that pass it. -/
private theorem filterMap_zipIdx_eq_filter_range' {α : Type} (p : α → Bool)
    (f : α × Nat → Option Nat) (hf : ∀ x, f x = if p x.1 then some x.2 else none) :
    ∀ (l : List α) (n : Nat) (g : Nat → Bool),
      (∀ i (h : i < l.length), g (n + i) = p l[i]) →
      (l.zipIdx n).filterMap f = (List.range' n l.length).filter g
  | [], _, _, _ => rfl
  | a :: l, n, g, agree => by
    have head : g n = p a := by
      have first := agree 0 (by simp)
      rwa [Nat.add_zero, List.getElem_cons_zero] at first
    have rest := filterMap_zipIdx_eq_filter_range' p f hf l (n + 1) g fun i h => by
      have := agree (i + 1) (by simp only [List.length_cons]; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    rw [List.zipIdx_cons, List.filterMap_cons, List.length_cons, List.range'_succ,
      List.filter_cons, rest, hf, head]
    cases p a <;> rfl

/-- From PQ, whether a registry position holds a candidate of an epoch: an unslashed validator
that is active in it. A position past the end of the registry holds none. -/
def isCandidateAt (state : BeaconState preset fork) (epoch : Epoch) (position : Nat) : Bool :=
  isActiveAt state epoch position && !(slashedFlagAt state position).getD false

/-- The candidate positions of a state are those below the size of its registry. -/
private theorem candidatePositions_eq (state : BeaconState preset fork) (epoch : Epoch) :
    (state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if isActiveValidator validator epoch && !validator.slashed then some index else none) =
      (List.range state.validators.data.size).filter (isCandidateAt state epoch) := by
  rw [List.range_eq_range']
  have := filterMap_zipIdx_eq_filter_range'
    (fun validator => isActiveValidator validator epoch && !validator.slashed)
    (fun (validator, index) =>
      if isActiveValidator validator epoch && !validator.slashed then some index else none)
    (fun _ => rfl) state.validators.data.toList 0 (isCandidateAt state epoch) fun i h => by
      have inside : i < state.validators.data.size := by simpa using h
      simp [isCandidateAt, isActiveAt, slashedFlagAt, Array.getElem?_eq_getElem inside]
  simpa using this

/-- Two registries with the same candidate positions, the second at least as long, have the same
candidates. -/
theorem pqProposerCandidates_eq_of_positions {s t : BeaconState preset fork} (pq : .pq ≤ fork)
    {epoch : Epoch} (grows : s.validators.data.size ≤ t.validators.data.size)
    (same : ∀ position, isCandidateAt t epoch position = isCandidateAt s epoch position) :
    pqProposerCandidates t pq epoch = pqProposerCandidates s pq epoch := by
  have positions : (List.range t.validators.data.size).filter (isCandidateAt t epoch) =
      (List.range s.validators.data.size).filter (isCandidateAt s epoch) := by
    rw [List.filter_congr (fun position _ => same position)]
    obtain ⟨extra, longer⟩ := Nat.exists_eq_add_of_le grows
    -- Past the end of the shorter registry no position holds a candidate.
    have tail : ((List.range extra).map (s.validators.data.size + ·)).filter
        (isCandidateAt s epoch) = [] :=
      List.filter_eq_nil_iff.mpr fun position member => by
        obtain ⟨offset, -, rfl⟩ := List.mem_map.mp member
        simp [isCandidateAt, isActiveAt]
    rw [longer, List.range_add, List.filter_append, tail, List.append_nil]
  simp only [pqProposerCandidates, candidatePositions_eq, positions]

/-- From Altair, a trace of epoch stages keeps the candidate positions of each epoch up to the
current epoch plus `MAX_SEED_LOOKAHEAD`. -/
theorem EpochTrace.isCandidateAt_eq (altair : .altair ≤ fork) {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) {epoch : Epoch}
    (low : epoch ≤ activityFixedEpoch s) (position : Nat) :
    isCandidateAt t epoch position = isCandidateAt s epoch position := by
  unfold isCandidateAt
  rw [activeKept_epochTrace altair trace epoch low position, trace.slashedFlagAt_eq position]

/-- From PQ, a trace of epoch stages keeps the candidates of each epoch up to the current epoch
plus `MAX_SEED_LOOKAHEAD`. -/
theorem EpochTrace.pqProposerCandidates_eq (pq : .pq ≤ fork) {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) {epoch : Epoch}
    (low : epoch ≤ activityFixedEpoch s) :
    pqProposerCandidates t pq epoch = pqProposerCandidates s pq epoch :=
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  pqProposerCandidates_eq_of_positions pq (stepKeeps_epochTrace altair trace).1
    (trace.isCandidateAt_eq altair low)

/-- The epoch of the draws, one past the seed lookahead, is at most the fixed epoch of a state when
the longest lookahead is longer than the shortest. -/
theorem drawEpoch_le_activityFixedEpoch
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.MAX_SEED_LOOKAHEAD.toNat)
    (state : BeaconState preset fork) :
    getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1 ≤ activityFixedEpoch state := by
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, UInt64.toNat_add, UInt64.toNat_add]
  have := (getCurrentEpoch state).toNat_lt
  have : (1 : UInt64).toNat = 1 := rfl
  omega

/-- The checked draw epoch, one past the seed lookahead, is the wrapping sum when it succeeds. -/
theorem drawEpoch_eq_of_ok {state : BeaconState preset fork} {epoch : Epoch}
    (computed : (do addChecked (← addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD) 1 :
      Except ArithError Epoch) = .ok epoch) :
    epoch = getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1 := by
  obtain ⟨middle, middleOk, lastAdd⟩ := bind_ok_iff.mp computed
  obtain ⟨middleFits, middleNat⟩ := addChecked_ok_iff.mp middleOk
  obtain ⟨epochFits, epochNat⟩ := addChecked_ok_iff.mp lastAdd
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [one] at epochFits epochNat
  rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_add, one, epochNat, middleNat]
  omega

/-! ## Without a candidate the epoch transition fails -/

/-- A weighted selection from no candidate fails. -/
theorem computeBalanceWeightedSelection_error_of_empty {state : BeaconState preset fork}
    {indices : Array ValidatorIndex} (empty : indices.size = 0) {seed : Bytes32} {size : UInt64}
    {shuffleIndices : Bool} {selected : Vector ValidatorIndex size.toNat} :
    computeBalanceWeightedSelection state indices seed size shuffleIndices ≠ .ok selected := by
  unfold computeBalanceWeightedSelection
  simp [empty, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- From Gloas, a proposer draw from no candidate fails. -/
theorem computeSlotProposer_error_of_empty (gloas : .glamsterdam ≤ fork)
    {state : BeaconState preset fork} {indices : Array ValidatorIndex} (empty : indices.size = 0)
    {seed : Bytes32} {proposer : ValidatorIndex} :
    computeSlotProposer state indices seed ≠ .ok proposer := by
  intro ok
  unfold computeSlotProposer at ok
  simp only [gloas, ↓reduceIte] at ok
  obtain ⟨selected, selectedOk, -⟩ := bind_ok_iff.mp ok
  exact computeBalanceWeightedSelection_error_of_empty empty selectedOk

/-- The schedule of an epoch, cut before and after the proposer lookahead. -/
theorem epochStages_eq_around_lookahead :
    EpochStage.epochStages = (readyStages ++ [.syncCommittees]) ++
      (.proposerLookahead :: [.attestingSetUpdate, .ptcWindow, .preregistrationExpiry]) := by
  simp only [EpochStage.epochStages, readyStages, EpochStage.tailStages, List.append_assoc, List.cons_append,
    List.nil_append]

/-- **From PQ, an epoch transition that succeeds had a candidate for the epoch that it draws.**

That epoch is one past the seed lookahead. The longest lookahead must be longer than the shortest,
as on mainnet and minimal, and an epoch must have a slot.

So a PQ state with no unslashed validator active in that epoch fails its epoch transition: the
proposer draw throws `noCandidates`, as upstream `compute_proposer_index` asserts a nonempty list. -/
theorem pqProposerCandidates_nonempty_of_processEpoch (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.MAX_SEED_LOOKAHEAD.toNat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) :
    ∃ candidates, pqProposerCandidates state pq
        (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) = .ok candidates ∧
      candidates.size ≠ 0 := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have trace := processEpoch_trace computed
  rw [epochStages_eq_around_lookahead, EpochTrace.append_iff] at trace
  obtain ⟨synced, ready, rest⟩ := trace
  cases rest with
  | cons looked _ =>
  have edge := EpochStage.action_cases.mp looked
  simp only [EpochStage.Edge, fulu, ↓reduceDIte] at edge
  -- The stages before the lookahead keep the slot, so the epoch it draws is the same.
  have slotEq : synced.slot = state.slot := (stepKeeps_epochTrace altair ready).2.1
  have epochEq : getCurrentEpoch synced = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slotEq]
  unfold processProposerLookahead at edge
  obtain ⟨epoch, epochOk, edge⟩ := bind_ok_iff.mp edge
  obtain ⟨last, lastOk, -⟩ := bind_ok_iff.mp edge
  -- The epoch it draws is the current epoch plus the seed lookahead plus one, with no overflow.
  have drawEq := epochEq ▸ drawEpoch_eq_of_ok (mapError_ok_iff.mp epochOk)
  subst drawEq
  unfold getBeaconProposerIndices at lastOk
  simp only [pq, ↓reduceDIte] at lastOk
  obtain ⟨candidates, candidatesOk, lastOk⟩ := bind_ok_iff.mp lastOk
  obtain ⟨seed, -, lastOk⟩ := bind_ok_iff.mp lastOk
  rw [ready.pqProposerCandidates_eq pq (drawEpoch_le_activityFixedEpoch lookahead state)]
    at candidatesOk
  refine ⟨candidates, candidatesOk, fun empty => ?_⟩
  -- Each slot of the epoch draws from no candidate, so the first draw fails.
  unfold computeProposerIndices at lastOk
  obtain ⟨start, -, lastOk⟩ := bind_ok_iff.mp lastOk
  have first := vector_mapM_ok_getElem lastOk 0 positive
  obtain ⟨slot, -, first⟩ := bind_ok_iff.mp first
  exact computeSlotProposer_error_of_empty gloas empty first

/-! ## The split of the draw premise -/

/-- From PQ, the candidates of an epoch fill its slots: there are at least `SLOTS_PER_EPOCH`. -/
def CandidatesFill (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  ∀ (pq : .pq ≤ fork) (candidates : Array ValidatorIndex),
    pqProposerCandidates state pq epoch = .ok candidates →
      preset.SLOTS_PER_EPOCH.toNat ≤ candidates.size

/-- The proposer draws of an epoch end once their list of candidates is not empty.

Whether a draw ends then depends on the hashes only, as for `ProposersDrawEnd`. -/
def ProposersDrawEndOfCandidates (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  ∀ seed, getSeed state epoch DOMAIN_BEACON_PROPOSER = .ok seed →
    ∀ slot, computeEpochAtSlot preset slot = epoch →
      ∀ candidates, proposerDrawCandidates state epoch = .ok candidates → candidates.size ≠ 0 →
        ∃ proposer, computeSlotProposer state candidates (proposerSlotSeed seed slot) = .ok proposer

/-- The payload timeliness draws of an epoch end once the members of their slot are not empty.

Whether a draw ends then depends on the hashes only, as for `PtcDrawsEnd`. -/
def PtcDrawsEndOfMembers (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  ∀ seed, getSeed state epoch DOMAIN_PTC_ATTESTER = .ok seed →
    ∀ slot, computeEpochAtSlot preset slot = epoch → ∀ members,
      slotCommitteeMembers state slot = .ok members → members.size ≠ 0 →
        ∃ committee, computeBalanceWeightedSelection state members
          (Cryptography.Hash.Sha256.hash32 ⟨seed.toArray ++ (ByteOrder.toLE 8 slot.toNat).toArray⟩)
          (ptcSize preset fork) false = .ok committee

/-- The draws of an epoch transition end once their lists are not empty: the part of
`EpochDrawsEnd` that depends on the hashes only.

Before PQ it is `EpochDrawsEnd` itself. From PQ it keeps the key check and asks the proposer and
payload timeliness draws only for lists that are not empty. -/
structure EpochDrawsEndOfCandidates (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) : Prop where
  /-- Before PQ, the draws end, as `EpochDrawsEnd` states. -/
  beforePq : fork < .pq → EpochDrawsEnd config checks state
  /-- From Altair, at a sync committee period, every key that the draw reads is valid. -/
  keys : .altair ≤ fork →
    (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
    ∀ ready, EpochTrace.run (EpochStage.action config checks) readyStages state = .ok ready →
      ∀ validator ∈ ready.validators.data,
        ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point
  /-- From PQ, the proposer draws one epoch past the seed lookahead end once they have a
  candidate. -/
  proposers : .pq ≤ fork → ∀ synced,
    EpochTrace.run (EpochStage.action config checks) (readyStages ++ [.syncCommittees]) state =
        .ok synced →
      (∀ validator ∈ synced.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset fork) →
      synced.validators.data.size ≤ 2 ^ 40 →
      ProposersDrawEndOfCandidates synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
  /-- From PQ, the payload timeliness draws of that epoch end once their slot has a member, on the
  state after the attesting-set update. -/
  ptc : .pq ≤ fork → ∀ updated,
    EpochTrace.run (EpochStage.action config checks)
        (readyStages ++ [.syncCommittees, .proposerLookahead, .attestingSetUpdate]) state =
      .ok updated →
      (∀ validator ∈ updated.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset fork) →
      updated.validators.data.size ≤ 2 ^ 40 →
      (ptcSize preset fork).toNat * updated.validators.data.size < 2 ^ 64 →
      PtcDrawsEndOfMembers updated (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)

/-- From PQ, the candidates to propose are the attesting candidates, as an array. -/
theorem pqProposerCandidates_of_getAttestingCandidates (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {epoch : Epoch} {candidates : List ValidatorIndex}
    (computed : getAttestingCandidates state epoch = .ok candidates) :
    pqProposerCandidates state pq epoch = .ok candidates.toArray := by
  unfold getAttestingCandidates at computed
  unfold pqProposerCandidates
  simp only [computed, bind, Except.bind, pure, Except.pure]

/-- The orbit draws as many members as the orbit size allows from its pool. -/
theorem computeOrbitIndices_length {state : BeaconState preset fork} {epoch : Epoch}
    {pool orbit : List ValidatorIndex}
    (computed : computeOrbitIndices config state epoch pool = .ok orbit) :
    orbit.length = min config.ORBIT_SIZE.toNat pool.length := by
  unfold computeOrbitIndices at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨drawn, drawnOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨length, -⟩ := mapM_eq_ok_iff.mp drawnOk
  rw [List.length_mergeSort, length, List.length_range]

/-- A list without repeats keeps all but at most the length of another list when it drops that
list's members. -/
private theorem length_le_add_filter_not_mem (core : List ValidatorIndex)
    {candidates : List ValidatorIndex} (distinct : candidates.Nodup) :
    candidates.length ≤ core.length + (candidates.filter (!core.contains ·)).length := by
  have split := List.length_eq_length_filter_add (l := candidates) (core.contains ·)
  have inCore : (candidates.filter (core.contains ·)).length ≤ core.length :=
    ((distinct.filter _).subperm fun x member => by
      simpa using (List.mem_filter.mp member).2).length_le
  omega

/-- **The attesting-set update writes a set that is read at its epoch.**

The epoch is one past the seed lookahead. The set has at least as many members as the orbit size or
the candidates of the epoch, whichever is fewer. -/
theorem processAttestingSetUpdate_written {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after) :
    ∃ candidates written,
      getAttestingCandidates state (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) =
        .ok candidates ∧
      getAttestingSet after pq (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) =
        .ok written ∧
      min config.ORBIT_SIZE.toNat candidates.length ≤ written.members.length := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  have drawEq := drawEpoch_eq_of_ok (mapError_ok_iff.mp epochOk)
  subst drawEq
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨candidatesNodup, -⟩ := getAttestingCandidates_spec candidatesOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk coreInside
  refine ⟨candidates, written, candidatesOk, ?_, ?_⟩
  · -- The ring holds the written set at its epoch, which the read checks.
    unfold getAttestingSet
    simp only [readCircular_writeCircular ringOk, writtenEpoch, beq_self_eq_true, bind,
      Except.bind]
    rfl
  · -- The set is the core and an orbit drawn from the other candidates.
    unfold computeAttestingSet at writtenOk
    obtain ⟨orbit, orbitOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedCore, storedCoreOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedOrbit, storedOrbitOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
    subst writtenOk
    have members : ∀ (epoch : Epoch) (count : UInt64),
        (AttestingSet.members ⟨epoch, storedCore, storedOrbit, count⟩).length =
          core.length + orbit.length := fun _ _ => by
      unfold AttestingSet.members
      rw [List.length_mergeSort, List.length_append, toAttestingSetIndices_ok storedCoreOk,
        toAttestingSetIndices_ok storedOrbitOk]
    rw [members, computeOrbitIndices_length orbitOk]
    have := length_le_add_filter_not_mem core candidatesNodup
    omega

/-- A committee count, times the slots of an epoch, is at most the size of the set it cuts when that
set fills the slots. -/
theorem committeeCountOf_mul_le {count : UInt64}
    (fill : preset.SLOTS_PER_EPOCH.toNat ≤ count.toNat) :
    (committeeCountOf preset count).toNat * preset.SLOTS_PER_EPOCH.toNat ≤ count.toNat := by
  have perEpoch : count.toNat / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat ≤
      count.toNat := Nat.div_mul_le_self _ _
  have quotient : count.toNat / preset.SLOTS_PER_EPOCH.toNat /
      preset.TARGET_COMMITTEE_SIZE.toNat ≤ count.toNat / preset.SLOTS_PER_EPOCH.toNat :=
    Nat.div_le_self _ _
  unfold committeeCountOf
  rw [UInt64.max_def, UInt64.min_def]
  split <;> split
  all_goals
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_div] at *
    first
      | (have one : (1 : UInt64).toNat = 1 := rfl; rw [one]; omega)
      | (calc _ ≤ count.toNat / preset.SLOTS_PER_EPOCH.toNat / preset.TARGET_COMMITTEE_SIZE.toNat *
            preset.SLOTS_PER_EPOCH.toNat := Nat.mul_le_mul_right _ (by omega)
          _ ≤ count.toNat := Nat.le_trans (Nat.mul_le_mul_right _ quotient) perEpoch)

/-- A committee cut from a shuffled list has the size between its two bounds. -/
theorem shuffledCommittee_size {indices : Array ValidatorIndex} {shuffled : Array UInt64}
    {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : shuffledCommittee indices shuffled index count = .ok committee) :
    committee.size = indices.size * (index.toNat + 1) / count.toNat -
      indices.size * index.toNat / count.toNat := by
  by_cases zero : count = 0
  · simp [shuffledCommittee, zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      at computed
  simp only [shuffledCommittee, zero, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    at computed
  split at computed
  · split at computed
    · cases computed
    · simp only [Except.ok.injEq] at computed
      subst computed
      simp
  · cases computed

/-- The members of a slot's committees are not empty when the set they are cut from fills the
slots of its epoch. -/
theorem slotCommitteeMembersOf_ne_empty (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {slot : Slot} {count : UInt64} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (sized : count.toNat = active.size) (fill : preset.SLOTS_PER_EPOCH.toNat ≤ active.size)
    {members : Array ValidatorIndex}
    (computed : slotCommitteeMembersOf preset slot (committeeCountOf preset count) active shuffled =
      .ok members) :
    members.size ≠ 0 := by
  have perSlotPos : 1 ≤ (committeeCountOf preset count).toNat := by
    unfold committeeCountOf
    rw [UInt64.max_def]
    split
    · rename_i le
      exact Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp le)
    · rfl
  have bound := committeeCountOf_mul_le (preset := preset) (sized ▸ fill)
  rw [sized] at bound
  unfold slotCommitteeMembersOf at computed
  obtain ⟨rest, restEq⟩ : ∃ rest, List.range (committeeCountOf preset count).toNat = 0 :: rest :=
    ⟨_, by
      rw [show (committeeCountOf preset count).toNat =
        ((committeeCountOf preset count).toNat - 1) + 1 by omega, List.range_succ_eq_map]⟩
  rw [restEq, List.foldlM_cons] at computed
  obtain ⟨first, firstOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨committee, committeeOk, firstOk⟩ := bind_ok_iff.mp firstOk
  simp only [pure, Except.pure, Except.ok.injEq] at firstOk
  subst firstOk
  -- The first committee of the slot holds a member, and the later ones only add members.
  unfold beaconCommitteeOf at committeeOk
  obtain ⟨position, -, committeeOk⟩ := bind_ok_iff.mp committeeOk
  obtain ⟨total, totalOk, committeeOk⟩ := bind_ok_iff.mp committeeOk
  obtain ⟨-, totalNat⟩ := (mulChecked_ok_iff).mp (mapError_ok_iff.mp totalOk)
  have size := shuffledCommittee_size (mapError_ok_iff.mp committeeOk)
  have totalPos : 0 < total.toNat := by
    rw [totalNat]
    exact Nat.mul_pos perSlotPos positive
  have totalLe : total.toNat ≤ active.size := totalNat ▸ bound
  have grows : active.size / total.toNat ≤ active.size * (position.toNat + 1) / total.toNat -
      active.size * position.toNat / total.toNat := by
    have low := Nat.div_mul_le_self (active.size * position.toNat) total.toNat
    have high := Nat.div_mul_le_self active.size total.toNat
    have sum : (active.size * position.toNat / total.toNat + active.size / total.toNat) *
        total.toNat ≤ active.size * (position.toNat + 1) := by
      rw [Nat.add_mul, Nat.mul_succ]
      omega
    have := (Nat.le_div_iff_mul_le totalPos).mpr sum
    omega
  have one : 1 ≤ active.size / total.toNat := (Nat.one_le_div_iff totalPos).mpr totalLe
  have kept := foldlM_ok_invariant (fun (members : Array ValidatorIndex) =>
      committee.size ≤ members.size)
    (fun _ _ _ before step => by
      obtain ⟨next, -, step⟩ := bind_ok_iff.mp step
      simp only [pure, Except.pure, Except.ok.injEq] at step
      subst step
      simp only [Array.size_append]
      omega)
    (by simp) computed
  omega

/-- From PQ, the members of a slot's committees are not empty when the attesting set of its epoch
fills the slots of an epoch. -/
theorem slotCommitteeMembers_ne_empty (pq : .pq ≤ fork)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {state : BeaconState preset fork} {slot : Slot}
    {set : AttestingSet preset}
    (setOk : getAttestingSet state pq (computeEpochAtSlot preset slot) = .ok set)
    (fill : preset.SLOTS_PER_EPOCH.toNat ≤ set.members.length) {members : Array ValidatorIndex}
    (computed : slotCommitteeMembers state slot = .ok members) :
    members.size ≠ 0 := by
  -- The active indices of the epoch are the members of its attesting set.
  have activeOk : getActiveValidatorIndicesChecked state (computeEpochAtSlot preset slot) =
      .ok set.members := by
    simp only [getActiveValidatorIndicesChecked, pq, ↓reduceDIte, setOk, bind, Except.bind, pure,
      Except.pure]
  unfold slotCommitteeMembers at computed
  obtain ⟨⟨active, shuffled⟩, shuffleOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, countOk, computed⟩ := bind_ok_iff.mp computed
  unfold attesterShuffle at shuffleOk
  obtain ⟨_, -, shuffleOk⟩ := bind_ok_iff.mp shuffleOk
  rw [activeOk] at shuffleOk
  obtain ⟨_, listOk, shuffleOk⟩ := bind_ok_iff.mp shuffleOk
  cases listOk
  obtain ⟨_, -, shuffleOk⟩ := bind_ok_iff.mp shuffleOk
  obtain ⟨_, -, shuffleOk⟩ := bind_ok_iff.mp shuffleOk
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at shuffleOk
  obtain ⟨rfl, -⟩ := shuffleOk
  unfold getCommitteeCountPerSlotChecked at countOk
  rw [activeOk] at countOk
  obtain ⟨_, listOk, countOk⟩ := bind_ok_iff.mp countOk
  cases listOk
  obtain ⟨size, sizeOk, countOk⟩ := bind_ok_iff.mp countOk
  simp only [pure, Except.pure, Except.ok.injEq] at countOk
  subst countOk
  have sized := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp sizeOk)).2
  exact slotCommitteeMembersOf_ne_empty positive (by simpa using sized) (by simpa using fill)
    computed

/-- **From PQ, the draws of an epoch end when its candidates fill the slots and the draws with
lists that are not empty end.**

The longest seed lookahead must be longer than the shortest, an epoch must have a slot, and the
orbit must be at least as large as an epoch's slots. Mainnet and minimal meet all three. -/
theorem EpochDrawsEnd.of_candidates
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.MAX_SEED_LOOKAHEAD.toNat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    {state : BeaconState preset fork}
    (fill : CandidatesFill state (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    (draws : EpochDrawsEndOfCandidates config checks state) :
    EpochDrawsEnd config checks state := by
  by_cases pq : .pq ≤ fork
  swap
  · exact draws.beforePq (Nat.lt_of_not_le pq)
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have low := drawEpoch_le_activityFixedEpoch lookahead state
  refine ⟨draws.keys, fun during => absurd pq (Nat.not_le_of_lt during.2),
    fun _ synced syncedOk capped few => ?_, fun during => absurd pq (Nat.not_le_of_lt during.2),
    fun _ updated updatedOk capped few room => ?_⟩
  · -- The stages before the draw keep the candidates, so the list it reads is not empty.
    intro seed seedOk slot slotEq candidates candidatesOk
    have read : pqProposerCandidates synced pq
        (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) = .ok candidates := by
      simpa [proposerDrawCandidates, pq] using candidatesOk
    rw [(EpochTrace.run_ok_iff.mp syncedOk).pqProposerCandidates_eq pq low] at read
    have many := fill pq candidates read
    exact draws.proposers pq synced syncedOk capped few seed seedOk slot slotEq candidates
      candidatesOk (by omega)
  · -- The update writes a set of at least as many members as the candidates, up to the orbit.
    have trace := EpochTrace.run_ok_iff.mp updatedOk
    rw [show readyStages ++ [.syncCommittees, .proposerLookahead, .attestingSetUpdate] =
        (readyStages ++ [.syncCommittees, .proposerLookahead]) ++ [.attestingSetUpdate] by simp,
      EpochTrace.append_iff] at trace
    obtain ⟨moved, movedTrace, last⟩ := trace
    cases last with
    | cons updateOk rest =>
    cases rest
    have edge := EpochStage.action_cases.mp updateOk
    simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
    obtain ⟨candidates, written, candidatesOk, writtenOk, sizeLe⟩ :=
      processAttestingSetUpdate_written edge
    have epochEq : getCurrentEpoch moved = getCurrentEpoch state := by
      simp only [getCurrentEpoch, (stepKeeps_epochTrace altair movedTrace).2.1]
    rw [epochEq] at candidatesOk writtenOk
    have read := pqProposerCandidates_of_getAttestingCandidates pq candidatesOk
    rw [movedTrace.pqProposerCandidates_eq pq low] at read
    have many := fill pq _ read
    rw [List.size_toArray] at many
    intro seed seedOk slot slotEq members membersOk
    exact draws.ptc pq updated updatedOk capped few room seed seedOk slot slotEq members membersOk
      (slotCommitteeMembers_ne_empty pq positive (slotEq ▸ writtenOk) (by omega) membersOk)

/-- On mainnet the longest seed lookahead, 4, is longer than the shortest, 1. -/
theorem seedLookaheadLonger_mainnet :
    Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat < Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat := by
  decide

/-- On minimal the longest seed lookahead, 4, is longer than the shortest, 1. -/
theorem seedLookaheadLonger_minimal :
    Preset.minimal.MIN_SEED_LOOKAHEAD.toNat < Preset.minimal.MAX_SEED_LOOKAHEAD.toNat := by
  decide

/-- On mainnet the orbit, 2048, is at least the 32 slots of an epoch. -/
theorem orbitFillsSlots_mainnet :
    Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ Config.mainnet.ORBIT_SIZE.toNat := by
  decide

/-- On minimal the orbit, 2048, is at least the 8 slots of an epoch. -/
theorem orbitFillsSlots_minimal :
    Preset.minimal.SLOTS_PER_EPOCH.toNat ≤ Config.minimal.ORBIT_SIZE.toNat := by
  decide

/-! ## Over a run of slots -/

/-- The draws of a run of slots end once their lists are not empty, at each state they read.

It is `DrawsEnd` with `EpochDrawsEndOfCandidates` at each epoch end. -/
def DrawsEndOfCandidates (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    ((reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot reached.state = .ok cached →
        EpochDrawsEndOfCandidates config checks cached) ∧
    ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota → UpgradeDrawsEnd upgrading

/-- At each epoch end that a run of slots reaches, the candidates of the epoch it draws fill the
slots. -/
def CandidatesFillAtEnds (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      CandidatesFill reached.state
        (getCurrentEpoch reached.state + preset.MIN_SEED_LOOKAHEAD + 1)

/-- **The draws of a run of slots end when the candidates fill the slots at each epoch end and the
draws with lists that are not empty end.** -/
theorem DrawsEnd.of_candidates
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.MAX_SEED_LOOKAHEAD.toNat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    {forked : ForkedBeaconState preset} {count : Nat}
    (fill : CandidatesFillAtEnds config checks forked count)
    (draws : DrawsEndOfCandidates config checks forked count) :
    DrawsEnd config checks forked count := by
  intro steps below reached reachedOk
  obtain ⟨atEnd, upgrades⟩ := draws steps below reached reachedOk
  refine ⟨fun boundary cached cachedOk => ?_, upgrades⟩
  obtain ⟨writes, rfl⟩ := processSlot_ok cachedOk
  exact EpochDrawsEnd.of_candidates lookahead positive orbit
    (fill steps below reached reachedOk boundary) (atEnd boundary _ cachedOk)

end EthLib.Consensus
