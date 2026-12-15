module

public import EthLib.Consensus.Proofs.Transition.Totality.EpochElectra
public import EthLib.Consensus.Proofs.Transition.Totality.RunHypotheses
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.AttestingSetUpdate

/-!
# Proofs: from PQ, `SLOTS_PER_EPOCH` candidates give each epoch draw a list

The draw premise `EpochDrawsEnd` splits into the count of candidates (`CandidatesFill`).

The rest is the draws ending once their lists are not empty (`EpochDrawsEndOfCandidates`).

A PQ epoch transition fails without a candidate (`pqProposerCandidates_nonempty_of_processEpoch`).
-/

-- From PQ the epoch transition draws for the epoch `e + MIN_SEED_LOOKAHEAD + 1`.
--
-- It draws the proposer of each slot from `pqProposerCandidates`.
--
-- It draws the payload timeliness committee of each slot from that slot's beacon committees.
--
-- Those are cut from the attesting set that the same transition writes.
--
-- That set holds only candidates.
--
-- A draw from an empty list throws `noCandidates`.
--
-- One candidate gives the proposer draw a list.
--
-- `SLOTS_PER_EPOCH` give each payload draw one, under the lookahead and orbit bounds.
--
-- Neither makes a draw end.
--
-- That still reads the seeds, the balances and, at a sync period, the keys.
--
-- A run assumes that the draws end (`DrawsEnd`).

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

/-- From PQ, whether a registry position holds an unslashed validator active in an epoch.

A position past the end of the registry holds none. -/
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

/-- Registries with the same candidate positions have the same candidates.

The second must be at least as long. -/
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

/-- From Altair, a trace of epoch stages keeps the candidate positions of early epochs.

Those epochs are at most the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
theorem EpochTrace.isCandidateAt_eq (altair : .altair ≤ fork) {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) {epoch : Epoch}
    (low : epoch ≤ activityFixedEpoch s) (position : Nat) :
    isCandidateAt t epoch position = isCandidateAt s epoch position := by
  unfold isCandidateAt
  rw [activeKept_epochTrace altair trace epoch low position, trace.slashedFlagAt_eq position]

/-- From PQ, a trace of epoch stages keeps the candidates of early epochs.

Those epochs are at most the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
theorem EpochTrace.pqProposerCandidates_eq (pq : .pq ≤ fork) {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) {epoch : Epoch}
    (low : epoch ≤ activityFixedEpoch s) :
    pqProposerCandidates t pq epoch = pqProposerCandidates s pq epoch :=
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  pqProposerCandidates_eq_of_positions pq (stepKeeps_epochTrace altair trace).1
    (trace.isCandidateAt_eq altair low)

/-- The epoch of the draws, one past the seed lookahead, is at most the fixed epoch of a state.

The longest lookahead must be longer than the shortest. -/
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
  simp only [EpochStage.epochStages, readyStages, EpochStage.tailStages, List.append_assoc,
    List.cons_append, List.nil_append]

/-- **From PQ, an epoch transition that succeeds had a candidate for the epoch that it draws.**

That epoch is one past the seed lookahead.

So without a candidate the transition fails, as upstream `compute_proposer_index` asserts. -/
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

The draws still read the seeds and the candidates' effective balances. -/
def ProposersDrawEndOfCandidates (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  ∀ seed, getSeed state epoch DOMAIN_BEACON_PROPOSER = .ok seed →
    ∀ slot, computeEpochAtSlot preset slot = epoch →
      ∀ candidates, proposerDrawCandidates state epoch = .ok candidates → candidates.size ≠ 0 →
        ∃ proposer, computeSlotProposer state candidates (proposerSlotSeed seed slot) = .ok proposer

/-- The payload timeliness draws of an epoch end once the members of their slot are not empty.

The draws still read the seeds and the members' effective balances. -/
def PtcDrawsEndOfMembers (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  ∀ seed, getSeed state epoch DOMAIN_PTC_ATTESTER = .ok seed →
    ∀ slot, computeEpochAtSlot preset slot = epoch → ∀ members,
      slotCommitteeMembers state slot = .ok members → members.size ≠ 0 →
        ∃ committee, computeBalanceWeightedSelection state members
          (Cryptography.Hash.Sha256.hash32 ⟨seed.toArray ++ (ByteOrder.toLE 8 slot.toNat).toArray⟩)
          (ptcSize preset fork) false = .ok committee

/-- The draws of an epoch transition end once their lists are not empty.

Before PQ it is `EpochDrawsEnd` itself.

From PQ only the proposer and PTC draw premises remain, each for a list with entries. -/
structure EpochDrawsEndOfCandidates (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) : Prop where
  /-- Before PQ, the draws end, as `EpochDrawsEnd` states. -/
  beforePq : fork < .pq → EpochDrawsEnd config checks state
  /-- Before PQ, from Altair, at a sync committee period, every key that the draw reads is valid.

  PQ draws no sync committee, and its key fields hold XMSS keys, which no BLS check accepts. -/
  keys : .altair ≤ fork ∧ fork < .pq →
    (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
    ∀ ready, EpochTrace.run (EpochStage.action config checks) readyStages state = .ok ready →
      ∀ validator ∈ ready.validators.data,
        ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point
  /-- From PQ, the proposer draws one past the seed lookahead end once they have a candidate. -/
  proposers : .pq ≤ fork → ∀ synced,
    EpochTrace.run (EpochStage.action config checks) (readyStages ++ [.syncCommittees]) state =
        .ok synced →
      (∀ validator ∈ synced.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset fork) →
      synced.validators.data.size ≤ 2 ^ 40 →
      ProposersDrawEndOfCandidates synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
  /-- From PQ, the payload timeliness draws of that epoch end once their slot has a member.

  They read the state after the attesting-set update. -/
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

/-- Dropping the members of another list from a list without repeats drops at most its length. -/
private theorem length_le_add_filter_not_mem (core : List ValidatorIndex)
    {candidates : List ValidatorIndex} (distinct : candidates.Nodup) :
    candidates.length ≤ core.length + (candidates.filter (!core.contains ·)).length := by
  have split := List.length_eq_length_filter_add (l := candidates) (core.contains ·)
  have inCore : (candidates.filter (core.contains ·)).length ≤ core.length :=
    ((distinct.filter _).subperm fun x member => by
      simpa using (List.mem_filter.mp member).2).length_le
  omega

/-- **The attesting-set update writes a set that is read at its epoch.**

The epoch is one past the seed lookahead.

The set has at least the fewer of the orbit size and the candidates of the epoch as members. -/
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
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨candidatesNodup, -⟩ := getAttestingCandidates_spec candidatesOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk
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

/-- A committee count, times the slots of an epoch, is at most the size of the set it cuts.

The set must fill the slots of an epoch. -/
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

/-- The members of a slot's committees are not empty when their set fills the slots. -/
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

/-- From PQ, a slot's committee members are not empty when its epoch's set fills the slots. -/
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

/-- **From PQ, the draws of an epoch end when its candidates fill the slots.**

The draws with lists that are not empty must end.

The longest seed lookahead must be longer than the shortest, and an epoch must have a slot.

The orbit must be at least as large as an epoch's slots.

Mainnet and minimal meet all three. -/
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

/-! ## Availability: the two premises that the draws of a PQ epoch need

Let `w = current + MIN_SEED_LOOKAHEAD + 1`.

From PQ the epoch draws the proposers and the payload timeliness committees of `w`.

A draw from an empty list throws `noCandidates`.

So each draw needs a list with an entry, and no run fact gives one:

- the proposer draw reads the candidates of `w`, after the sync committee stage;
- each payload draw reads the members of its slot's beacon committees;
- the attesting-set update cuts those committees from the set of `w`.

`PqDrawsAvailable` names both.

A well-formed set of 31 attesters on mainnet leaves the first slot of its epoch empty.

`slotCommitteeMembers_eq_empty_of_31_mainnet` shows it, and then `compute_ptc` fails.
-/

/-- From PQ, the draws of the epoch past the seed lookahead have something to draw from.

- `proposers`: after the sync committee stage, the candidates to propose in `w` are not empty.
- `committees`: after the attesting-set update, each slot of `w` has a committee member.

Here `w = current + MIN_SEED_LOOKAHEAD + 1`. -/
structure PqDrawsAvailable (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) : Prop where
  /-- The proposer draw of `w` has a candidate. -/
  proposers : .pq ≤ fork → ∀ synced,
    EpochTrace.run (EpochStage.action config checks) (readyStages ++ [.syncCommittees]) state =
        .ok synced →
      ∀ candidates, proposerDrawCandidates synced
          (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) = .ok candidates →
        candidates.size ≠ 0
  /-- Each slot of `w` has a member in its beacon committees. -/
  committees : .pq ≤ fork → ∀ updated,
    EpochTrace.run (EpochStage.action config checks)
        (readyStages ++ [.syncCommittees, .proposerLookahead, .attestingSetUpdate]) state =
      .ok updated →
      ∀ slot, computeEpochAtSlot preset slot =
          getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1 →
        ∀ members, slotCommitteeMembers updated slot = .ok members → members.size ≠ 0

/-- Before PQ the epoch draws nothing from an attesting set, so both premises hold. -/
theorem PqDrawsAvailable.of_lt (before : fork < .pq) (state : BeaconState preset fork) :
    PqDrawsAvailable config checks state :=
  ⟨fun pq => absurd pq (Nat.not_le_of_lt before), fun pq => absurd pq (Nat.not_le_of_lt before)⟩

/-- **The draws of an epoch transition end when they end on lists with entries, and have them.**

`EpochDrawsEndOfCandidates` asks each draw to end once its list has an entry.

`PqDrawsAvailable` gives the entries. -/
theorem EpochDrawsEnd.of_available {state : BeaconState preset fork}
    (draws : EpochDrawsEndOfCandidates config checks state)
    (available : PqDrawsAvailable config checks state) :
    EpochDrawsEnd config checks state := by
  by_cases pq : .pq ≤ fork
  swap
  · exact draws.beforePq (Nat.lt_of_not_le pq)
  refine ⟨draws.keys, fun during => absurd pq (Nat.not_le_of_lt during.2),
    fun _ synced syncedOk capped few => ?_, fun during => absurd pq (Nat.not_le_of_lt during.2),
    fun _ updated updatedOk capped few room => ?_⟩
  · intro seed seedOk slot slotEq candidates candidatesOk
    exact draws.proposers pq synced syncedOk capped few seed seedOk slot slotEq candidates
      candidatesOk (available.proposers pq synced syncedOk candidates candidatesOk)
  · intro seed seedOk slot slotEq members membersOk
    exact draws.ptc pq updated updatedOk capped few room seed seedOk slot slotEq members membersOk
      (available.committees pq updated updatedOk slot slotEq members membersOk)

/-! ### Control: 31 attesters on mainnet leave a slot with no committee -/

/-- On mainnet, 31 active validators make one committee per slot. -/
theorem committeeCountOf_31_mainnet : committeeCountOf Preset.mainnet 31 = 1 := by
  decide

/-- On mainnet, 31 validators in one committee per slot leave the epoch's first slot empty.

The epoch has 32 committees, and committee 0 holds `31 * 1 / 32 - 31 * 0 / 32 = 0` members. -/
theorem slotCommitteeMembersOf_eq_empty_of_31 {slot : Slot} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} (sized : active.size = 31) (first : slot.toNat % 32 = 0)
    {members : Array ValidatorIndex}
    (computed : slotCommitteeMembersOf Preset.mainnet slot (committeeCountOf Preset.mainnet 31)
      active shuffled = .ok members) :
    members.size = 0 := by
  rw [committeeCountOf_31_mainnet] at computed
  unfold slotCommitteeMembersOf at computed
  rw [show (1 : UInt64).toNat = 1 from rfl, show List.range 1 = [0] from rfl,
    List.foldlM_cons] at computed
  obtain ⟨first', firstOk, computed⟩ := bind_ok_iff.mp computed
  simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨committee, committeeOk, firstOk⟩ := bind_ok_iff.mp firstOk
  simp only [pure, Except.pure, Except.ok.injEq] at firstOk
  subst firstOk
  unfold beaconCommitteeOf at committeeOk
  obtain ⟨position, positionOk, committeeOk⟩ := bind_ok_iff.mp committeeOk
  obtain ⟨total, totalOk, committeeOk⟩ := bind_ok_iff.mp committeeOk
  obtain ⟨-, totalNat⟩ := (mulChecked_ok_iff).mp (mapError_ok_iff.mp totalOk)
  -- The slot is the first of its epoch, so the committee is committee 0 of 32.
  have positionNat : position.toNat = 0 := by
    obtain ⟨product, productOk, sumOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp positionOk)
    obtain ⟨-, productNat⟩ := mulChecked_ok_iff.mp productOk
    obtain ⟨-, sumNat⟩ := addChecked_ok_iff.mp sumOk
    have slotMod : (slot % Preset.mainnet.SLOTS_PER_EPOCH).toNat = 0 := by
      rw [UInt64.toNat_mod]
      exact first
    rw [sumNat, productNat, slotMod]
    rfl
  have size := shuffledCommittee_size (mapError_ok_iff.mp committeeOk)
  rw [positionNat, totalNat, sized] at size
  simp only [Array.size_append, List.size_toArray, List.length_nil, Nat.zero_add, size]
  decide

/-- **Control: from PQ on mainnet, an attesting set of 31 members leaves a slot with no committee.**

The set is any set that the state reads at the epoch of the slot, well formed or not.

The slot is the first of its epoch.

So `compute_ptc` has no candidate at that slot and fails.

`computeBalanceWeightedSelection_error_of_empty` gives the failure.

The availability premise `PqDrawsAvailable.committees` excludes this state.

The control does not show that a run reaches such a state. -/
theorem slotCommitteeMembers_eq_empty_of_31_mainnet {fork : Fork} (pq : .pq ≤ fork)
    {state : BeaconState Preset.mainnet fork} {slot : Slot} {set : AttestingSet Preset.mainnet}
    (setOk : getAttestingSet state pq (computeEpochAtSlot Preset.mainnet slot) = .ok set)
    (thirtyOne : set.members.length = 31) (first : slot.toNat % 32 = 0)
    {members : Array ValidatorIndex}
    (computed : slotCommitteeMembers state slot = .ok members) :
    members.size = 0 := by
  -- The active indices of the epoch are the members of its attesting set.
  have activeOk : getActiveValidatorIndicesChecked state (computeEpochAtSlot Preset.mainnet slot) =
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
  have size31 : size = 31 := by
    apply UInt64.toNat_inj.mp
    rw [sized]
    simpa using thirtyOne
  subst size31
  exact slotCommitteeMembersOf_eq_empty_of_31 (by simpa using thirtyOne) first computed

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

/-- At each epoch end of a run of slots, the candidates of the epoch it draws fill the slots. -/
def CandidatesFillAtEnds (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      CandidatesFill reached.state
        (getCurrentEpoch reached.state + preset.MIN_SEED_LOOKAHEAD + 1)

/-- **The draws of a run of slots end when the candidates fill the slots at each epoch end.**

The draws with lists that are not empty must end. -/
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

/-- At each epoch end of a run of slots, the draws of the epoch have something to draw from. -/
def DrawsAvailableAtEnds (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → PqDrawsAvailable config checks cached

/-- **The draws of a run of slots end when they end on lists with entries, and have them.** -/
theorem DrawsEnd.of_available {forked : ForkedBeaconState preset} {count : Nat}
    (draws : DrawsEndOfCandidates config checks forked count)
    (available : DrawsAvailableAtEnds config checks forked count) :
    DrawsEnd config checks forked count := by
  intro steps below reached reachedOk
  obtain ⟨atEnd, upgrades⟩ := draws steps below reached reachedOk
  exact ⟨fun boundary cached cachedOk => EpochDrawsEnd.of_available (atEnd boundary cached cachedOk)
    (available steps below reached reachedOk boundary cached cachedOk), upgrades⟩

/-- Draws that end on every list end on the lists with entries. -/
theorem EpochDrawsEndOfCandidates.of_drawsEnd {state : BeaconState preset fork}
    (draws : EpochDrawsEnd config checks state) : EpochDrawsEndOfCandidates config checks state :=
  ⟨fun _ => draws, draws.keys,
    fun pq synced syncedOk capped few seed seedOk slot slotEq candidates candidatesOk _ =>
      draws.proposers (Nat.le_trans (by decide) pq) synced syncedOk capped few seed seedOk slot
        slotEq candidates candidatesOk,
    fun pq updated updatedOk capped few room seed seedOk slot slotEq members membersOk _ =>
      draws.ptcPq pq updated updatedOk capped few room seed seedOk slot slotEq members membersOk⟩

/-- The draws of a run of slots that end on every list end on the lists with entries. -/
theorem DrawsEndOfCandidates.of_drawsEnd {forked : ForkedBeaconState preset} {count : Nat}
    (draws : DrawsEnd config checks forked count) :
    DrawsEndOfCandidates config checks forked count := by
  intro steps below reached reachedOk
  obtain ⟨atEnd, upgrades⟩ := draws steps below reached reachedOk
  exact ⟨fun boundary cached cachedOk =>
    EpochDrawsEndOfCandidates.of_drawsEnd (atEnd boundary cached cachedOk), upgrades⟩

end EthLib.Consensus
