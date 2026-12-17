module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Transition.UpgradePq
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the attesting sets that the upgrade to PQ writes

The upgrade starts the ring with empty sets, so its sets are well formed.

It then writes the sets of the upgrade epoch and the next, each from the candidates of its epoch.

Each written member is a candidate, so a validator of the registry active at the set's epoch.

The candidates are distinct positions, so the core and the orbit repeat no member.

So the upgrade gives `AttestingSetsWellFormed`.

The rest of the upgrade, the proposer lookahead and the departure queues, writes no read of a set.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## Reads after one write -/

/-- After one set is written at its epoch, a read returns that set at that epoch or an old read. -/
theorem getAttestingSet_of_writeCircular {state : BeaconState preset fork} {late : .pq ≤ fork}
    {epoch : Epoch} {written : AttestingSet preset}
    {ring : Vector (AttestingSet preset) preset.ATTESTING_SET_EPOCHS.toNat}
    (computed : writeCircular (state.attestingSets late) epoch written = .ok ring)
    (writtenEpoch : written.epoch = epoch) {read : Epoch} {attestingSet : AttestingSet preset}
    (readOk : getAttestingSet { state with attestingSets := fun _ => ring } late read =
      .ok attestingSet) :
    (read = epoch ∧ attestingSet = written) ∨ getAttestingSet state late read = .ok attestingSet :=
    by
  unfold getAttestingSet at readOk ⊢
  dsimp only at readOk ⊢
  by_cases same : epoch % preset.ATTESTING_SET_EPOCHS = read % preset.ATTESTING_SET_EPOCHS
  · -- The slot of the written epoch holds the written set, whose epoch must be the read.
    rw [show readCircular ring read = .ok written by
      rw [← readCircular_writeCircular computed]
      unfold readCircular
      split
      · rfl
      · simp only [Except.ok.injEq]
        congr 2
        exact same.symm] at readOk
    simp only [bind, Except.bind] at readOk
    split at readOk
    · rename_i fresh
      simp only [pure, Except.pure, Except.ok.injEq] at readOk
      refine .inl ⟨?_, readOk.symm⟩
      rw [← writtenEpoch]
      simpa using (beq_iff_eq.mp fresh).symm
    · simp [throw, throwThe, MonadExceptOf.throw] at readOk
  · rw [readCircular_writeCircular_of_ne computed same] at readOk
    exact .inr readOk

/-- Writing one set keeps the sets well formed.

The set must be of its epoch, repeat no member, and hold validators active at that epoch.

Its epoch must be at most `MIN_SEED_LOOKAHEAD + 1` after the current one. -/
theorem AttestingSetsWellFormed.of_writeCircular {state : BeaconState preset fork}
    {late : .pq ≤ fork} {epoch : Epoch} {written : AttestingSet preset}
    {ring : Vector (AttestingSet preset) preset.ATTESTING_SET_EPOCHS.toNat}
    (computed : writeCircular (state.attestingSets late) epoch written = .ok ring)
    (writtenEpoch : written.epoch = epoch) (writtenNodup : written.members.Nodup)
    (writtenActive : ∀ index ∈ written.members, ∃ validator,
      state.validators.data[index.toNat]? = some validator ∧
        isActiveValidator validator epoch = true)
    (window : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1)
    (wellFormed : AttestingSetsWellFormed state) :
    AttestingSetsWellFormed { state with attestingSets := fun _ => ring } := by
  refine ⟨fun pq read attestingSet readOk => ?_, fun pq read attestingSet readOk => ?_,
    fun pq read attestingSet readOk => ?_, fun pq read attestingSet readOk nonempty => ?_⟩
  · rcases getAttestingSet_of_writeCircular computed writtenEpoch readOk with ⟨-, rfl⟩ | old
    · exact writtenNodup
    · exact wellFormed.nodup pq read attestingSet old
  · intro index member
    rcases getAttestingSet_of_writeCircular computed writtenEpoch readOk with ⟨-, rfl⟩ | old
    · obtain ⟨_, found, -⟩ := writtenActive index member
      exact (Array.getElem?_eq_some_iff.mp found).1
    · exact wellFormed.inRange pq read attestingSet old index member
  · intro index member validator found
    rcases getAttestingSet_of_writeCircular computed writtenEpoch readOk with ⟨rfl, rfl⟩ | old
    · obtain ⟨other, read', isActive⟩ := writtenActive index member
      rw [found, Option.some.injEq] at read'
      exact read' ▸ isActive
    · exact wellFormed.active pq read attestingSet old index member validator found
  · -- The write keeps the slot, so the current epoch.
    rcases getAttestingSet_of_writeCircular computed writtenEpoch readOk with ⟨-, rfl⟩ | old
    · rw [writtenEpoch]
      exact window
    · exact wellFormed.tagged pq read attestingSet old nonempty

/-- A ring of empty sets is well formed: every set read from it has no member. -/
theorem AttestingSetsWellFormed.of_replicate {state : BeaconState preset fork}
    (empty : ∀ late : .pq ≤ fork, state.attestingSets late = Vector.replicate _ default) :
    AttestingSetsWellFormed state := by
  have members : ∀ (late : .pq ≤ fork) (read : Epoch) (attestingSet : AttestingSet preset),
      getAttestingSet state late read = .ok attestingSet → attestingSet.members = [] := by
    intro late read attestingSet readOk
    unfold getAttestingSet at readOk
    rw [empty late] at readOk
    unfold readCircular at readOk
    dsimp only at readOk
    by_cases nonzero : preset.ATTESTING_SET_EPOCHS = 0
    · simp [nonzero, bind, Except.bind] at readOk
    simp only [nonzero, ↓reduceDIte, Vector.getElem_replicate, bind, Except.bind] at readOk
    split at readOk
    · simp only [pure, Except.pure, Except.ok.injEq] at readOk
      subst readOk
      show (AttestingSet.empty 0 : AttestingSet preset).members = []
      simp [AttestingSet.members, AttestingSet.empty]
    · simp [throw, throwThe, MonadExceptOf.throw] at readOk
  refine ⟨fun late read attestingSet readOk => ?_, fun late read attestingSet readOk => ?_,
    fun late read attestingSet readOk => ?_, fun late read attestingSet readOk => ?_⟩
  all_goals rw [members late read attestingSet readOk]
  all_goals simp

/-! ## The window of the set epochs -/

/-- The update keeps every set with a member near the current epoch.

It writes the set of `MIN_SEED_LOOKAHEAD + 1` epochs ahead, and keeps the slot. -/
theorem AttestingSetsTagged.of_processAttestingSetUpdate {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after)
    (tagged : AttestingSetsTagged state) : AttestingSetsTagged after := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk coreInside
  -- The epoch written is the current one plus `MIN_SEED_LOOKAHEAD + 1`.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  intro late read attestingSet readOk nonempty
  rcases getAttestingSet_of_writeCircular
    (state := { state with coreEntryBalance := fun _ => kept }) ringOk writtenEpoch readOk with
    ⟨-, rfl⟩ | old
  · rw [writtenEpoch]
    show epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1
    simp only [UInt64.toNat_one] at epochEq
    omega
  · exact tagged late read attestingSet old nonempty

/-- The upgrade writes the set of the epoch after its own, so that epoch fits in 64 bits. -/
theorem upgradeAttestingSets_next {config : Config} {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q) : (getCurrentEpoch p).toNat + 1 < 2 ^ 64 := by
  unfold upgradeAttestingSets at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, nextOk, -⟩ := bind_ok_iff.mp ok
  rw [liftArith, mapError_ok_iff] at nextOk
  simpa using (Uint64.addChecked_ok_iff.mp nextOk).1

/-! ## The upgrade core is ranked once

Spec 98f9ffe58 has `initialize_attesting_sets` rank the upgrade core once for both epochs.

Before it, `compute_upgrade_attesting_set` ranked it again for each epoch.

It read the state after the previous write, which changes only the ring.

The ranking does not read the ring, so the sets are the same (`upgradeAttestingSets_eq`).

Spec fcf6be687 then stores the upgrade core for both epochs without filtering it by candidates.

That filter kept every member (`computeUpgradeAttestingSet_eq`).

A member is active at the upgrade epoch, unslashed and not exiting, so it is a candidate later.
-/

/-- A seed exists only for an epoch before `FAR_FUTURE_EPOCH`.

The seed reads the mix `EPOCHS_PER_HISTORICAL_VECTOR` epochs on, so that sum fits 64 bits.

The mixes are not empty, so that number of epochs is not zero. -/
theorem getSeed_lt_farFuture {state : BeaconState preset fork} {epoch : Epoch}
    {domain : DomainType} {seed : Bytes32} (computed : getSeed state epoch domain = .ok seed) :
    epoch < FAR_FUTURE_EPOCH := by
  unfold getSeed getRandaoMix readCircular at computed
  obtain ⟨shifted, shiftedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨-, -, computed⟩ := bind_ok_iff.mp computed
  rw [liftArith, mapError_ok_iff] at shiftedOk
  obtain ⟨sum, sumOk, -⟩ := bind_ok_iff.mp shiftedOk
  have room := (addChecked_ok_iff.mp sumOk).1
  -- An empty buffer of mixes has no mix to read.
  split at computed
  · cases computed
  rename_i nonzero
  have positive : 0 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    rcases Nat.eq_zero_or_pos preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat with zero | positive
    · exact absurd (UInt64.toNat_inj.mp (by simpa using zero)) nonzero
    · exact positive
  rw [UInt64.lt_iff_toNat_lt]
  change epoch.toNat < 2 ^ 64 - 1
  omega

/-- A member of the upgrade core is a candidate of each later epoch before `FAR_FUTURE_EPOCH`.

It is a candidate of the upgrade epoch, so active then and unslashed, and it is not exiting. -/
theorem computeUpgradeCore_mem_candidates {post : BeaconState preset .pq}
    {upgradeCore : List ValidatorIndex} (core : computeUpgradeCore config post = .ok upgradeCore)
    {epoch : Epoch} {candidates : List ValidatorIndex}
    (computed : getAttestingCandidates post epoch = .ok candidates)
    (late : getCurrentEpoch post ≤ epoch) (early : epoch < FAR_FUTURE_EPOCH) :
    ∀ index ∈ upgradeCore, index ∈ candidates := by
  unfold computeUpgradeCore at core
  obtain ⟨first, firstOk, core⟩ := bind_ok_iff.mp core
  obtain ⟨eligible, eligibleOk, core⟩ := bind_ok_iff.mp core
  obtain ⟨sorted, sortedOk, core⟩ := bind_ok_iff.mp core
  simp only [pure, Except.pure, Except.ok.injEq] at core
  subst core
  intro index member
  have chosen := (sortByCoreRank_perm sortedOk).mem_iff.mp (List.mem_of_mem_take member)
  obtain ⟨validator, read, far⟩ := mem_nonExiting eligibleOk chosen
  obtain ⟨-, firstActive⟩ := getAttestingCandidates_spec firstOk
  obtain ⟨other, otherRead, active, unslashed⟩ :=
    firstActive index ((nonExiting_sublist eligibleOk).subset chosen)
  rw [read, Option.some.injEq] at otherRead
  subst otherRead
  refine mem_getAttestingCandidates computed read ?_ unslashed
  -- Active from the upgrade epoch on, and never exiting.
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active ⊢
  rw [far]
  exact ⟨UInt64.le_trans active.1 late, early⟩

/-- **The filter of the upgrade core by the epoch's candidates kept every member.**

`compute_upgrade_attesting_set` at 1a11b371e filters the upgrade core by the epoch's candidates.

`initialize_attesting_sets` at fcf6be687 does not.

They compute the same set for each epoch from the upgrade epoch on.

Past `FAR_FUTURE_EPOCH - 1` both fail at the same read of the seed. -/
theorem computeUpgradeAttestingSet_eq {post : BeaconState preset .pq}
    {upgradeCore : List ValidatorIndex} (core : computeUpgradeCore config post = .ok upgradeCore)
    {epoch : Epoch} (late : getCurrentEpoch post ≤ epoch) :
    computeUpgradeAttestingSet config post epoch =
      computeUpgradeAttestingSetWith config post upgradeCore epoch := by
  unfold computeUpgradeAttestingSet computeUpgradeAttestingSetWith
  simp only [core, bind, Except.bind]
  cases candidatesOk : getAttestingCandidates post epoch with
  | error => rfl
  | ok candidates =>
    simp only
    cases seedOk : getSeed post epoch DOMAIN_ORBIT with
    | error =>
      -- The orbit reads the seed first, whatever the core.
      simp only [computeAttestingSet, computeOrbitIndices, seedOk, bind, Except.bind]
    | ok seed =>
      have kept := computeUpgradeCore_mem_candidates core candidatesOk late
        (getSeed_lt_farFuture seedOk)
      rw [List.filter_eq_self.mpr fun index member => by
        simpa using kept index member]

/-- Writing a set with a given upgrade core changes only the attesting sets. -/
theorem writeUpgradeAttestingSetWith_frame {config : Config} {p q : BeaconState preset .pq}
    {upgradeCore : List ValidatorIndex} {epoch : Epoch}
    (ok : writeUpgradeAttestingSetWith config upgradeCore p epoch = .ok q) :
    q = { p with attestingSets := q.attestingSets } := by
  unfold writeUpgradeAttestingSetWith at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, rfl⟩ := ok
  rfl

/-- The write of `compute_upgrade_attesting_set` at 1a11b371e uses the upgrade core it ranks.

It writes the same set as the upgrade at fcf6be687, for each epoch from the upgrade epoch on. -/
theorem writeUpgradeAttestingSet_eq {config : Config} {p : BeaconState preset .pq}
    {upgradeCore : List ValidatorIndex} (core : computeUpgradeCore config p = .ok upgradeCore)
    {epoch : Epoch} (late : getCurrentEpoch p ≤ epoch) :
    writeUpgradeAttestingSet config p epoch =
      writeUpgradeAttestingSetWith config upgradeCore p epoch := by
  unfold writeUpgradeAttestingSet writeUpgradeAttestingSetWith
  rw [computeUpgradeAttestingSet_eq core late]

/-- Ranking the upgrade core again before each epoch writes the sets of the core ranked once.

The epochs are from the upgrade epoch on. -/
theorem foldlM_writeUpgradeAttestingSet_eq {config : Config} {upgradeCore : List ValidatorIndex} :
    ∀ {epochs : List Epoch} {p : BeaconState preset .pq},
      computeUpgradeCore config p = .ok upgradeCore →
        (∀ epoch ∈ epochs, getCurrentEpoch p ≤ epoch) →
        epochs.foldlM (writeUpgradeAttestingSet config) p =
          epochs.foldlM (writeUpgradeAttestingSetWith config upgradeCore) p
  | [], _, _, _ => rfl
  | epoch :: rest, p, core, late => by
    simp only [List.foldlM_cons]
    rw [writeUpgradeAttestingSet_eq core (late epoch List.mem_cons_self)]
    cases written : writeUpgradeAttestingSetWith config upgradeCore p epoch with
    | error => rfl
    | ok q =>
      simp only [bind, Except.bind]
      -- The write changes only the ring, so neither the core nor the current epoch.
      have frame := writeUpgradeAttestingSetWith_frame written
      apply foldlM_writeUpgradeAttestingSet_eq
      · rw [frame]
        exact core
      · intro later member
        rw [frame]
        exact late later (List.mem_cons_of_mem _ member)

/-- **The upgrade's attesting sets are unchanged by specs 98f9ffe58 and fcf6be687.**

`upgradeAttestingSets`, PQ `initialize_attesting_sets` at fcf6be687, ranks the upgrade core once.

It stores that core for both epochs, unfiltered (`computeUpgradeAttestingSet_eq`).

It writes the sets that `compute_upgrade_attesting_set` at 1a11b371e computes.

Those are the sets of the upgrade epoch and the next.

They differ only in the error they raise when the epoch after the upgrade does not fit. -/
theorem upgradeAttestingSets_eq {config : Config} {post : BeaconState preset .pq}
    (room : (getCurrentEpoch post).toNat + 1 < 2 ^ 64) :
    upgradeAttestingSets config post = (do
      let epoch := getCurrentEpoch post
      let post ← writeUpgradePreviousSet post
      [epoch, ← liftArith (addChecked epoch 1)].foldlM (writeUpgradeAttestingSet config) post) := by
  obtain ⟨next, nextOk⟩ : ∃ next, addChecked (getCurrentEpoch post) 1 = .ok next :=
    ⟨_, Uint64.addChecked_ok_iff.mpr ⟨by simpa using room, toNat_add_of_lt (by simpa using room)⟩⟩
  unfold upgradeAttestingSets
  simp only [liftArith, nextOk, Except.mapError, bind, Except.bind]
  cases previous : writeUpgradePreviousSet post with
  | error => rfl
  | ok middle =>
    simp only
    cases core : computeUpgradeCore config middle with
    | error e =>
      simp only [List.foldlM_cons, writeUpgradeAttestingSet, computeUpgradeAttestingSet, core,
        bind, Except.bind]
    | ok upgradeCore =>
      -- The empty set of the epoch before changes only the ring, so not the current epoch.
      have same : getCurrentEpoch middle = getCurrentEpoch post := by
        unfold writeUpgradePreviousSet at previous
        dsimp only at previous
        split at previous
        · obtain ⟨_, -, previous⟩ := bind_ok_iff.mp previous
          simp only [pure, Except.pure, Except.ok.injEq] at previous
          subst previous
          rfl
        · cases previous
          rfl
      refine (foldlM_writeUpgradeAttestingSet_eq core fun epoch member => ?_).symm
      -- Both epochs are from the upgrade epoch on.
      have nextEq := (addChecked_ok_iff.mp nextOk).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [same, UInt64.le_iff_toNat_le]
      rcases member with rfl | rfl
      · exact Nat.le_refl _
      · simp only [UInt64.toNat_one] at nextEq
        omega

/-! ## The sets of the upgrade -/

/-- The entrants of a core repeat no index when the candidates repeat none. -/
theorem getCoreEntrants_nodup {state : BeaconState preset fork} {epoch : Epoch}
    {core candidates entrants : List ValidatorIndex}
    (computed : getCoreEntrants state epoch core candidates = .ok entrants)
    (nodup : candidates.Nodup) : entrants.Nodup := by
  unfold getCoreEntrants at computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨each, rfl⟩ := filterMapM_except_ok rankedOk
  apply ((List.mergeSort_perm _ _).map _).nodup_iff.mpr
  rw [List.map_filterMap]
  refine (filterMap_sublist_map (h := id) fun candidate inside => ?_).nodup (by simpa using nodup)
  -- A step keeps a candidate's own index, or nothing.
  have step := each candidate inside
  generalize exceptValue _ candidate = value at step ⊢
  cases value with
  | none => exact .inl rfl
  | some pair =>
    refine .inr ?_
    simp only [Option.map_some, Option.some.injEq, id]
    revert step
    split
    · intro step; cases step
    intro step
    obtain ⟨validator, -, step⟩ := bind_ok_iff.mp step
    split at step
    · cases step
    obtain ⟨_, rankOk, step⟩ := bind_ok_iff.mp step
    cases step
    -- Ring `get_core_rank` at a8b0e5ed6 keeps the candidate index in its third field.
    unfold coreRank at rankOk
    obtain ⟨_, -, rankOk⟩ := bind_ok_iff.mp rankOk
    obtain ⟨_, -, rankOk⟩ := bind_ok_iff.mp rankOk
    cases rankOk
    rfl

/-- **The upgrade core has at most `CORE_SIZE` validators.**

PQ `initialize_attesting_sets` at 4f23e3e64 cuts the ranked candidates to `CORE_SIZE`.

Its validators are candidates of the upgrade epoch, and repeat none. -/
theorem computeUpgradeCore_spec {post : BeaconState preset .pq} {upgradeCore : List ValidatorIndex}
    (computed : computeUpgradeCore config post = .ok upgradeCore) :
    upgradeCore.length ≤ config.CORE_SIZE.toNat ∧ upgradeCore.Nodup ∧
      ∃ candidates, getAttestingCandidates post (getCurrentEpoch post) = .ok candidates ∧
        ∀ index ∈ upgradeCore, index ∈ candidates := by
  unfold computeUpgradeCore at computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨eligible, eligibleOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨sorted, sortedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  have sub := nonExiting_sublist eligibleOk
  have perm := sortByCoreRank_perm sortedOk
  refine ⟨List.length_take_le _ _, ?_, candidates, candidatesOk, fun index member =>
    sub.subset (perm.mem_iff.mp (List.mem_of_mem_take member))⟩
  exact ((perm.nodup_iff.mpr ((getAttestingCandidates_spec candidatesOk).1.sublist sub)).sublist
    (List.take_sublist _ _))

/-- An attesting set of the upgrade is of its epoch, and holds candidates of that epoch.

Each is a validator of the registry active at the epoch.

The set repeats no member. -/
theorem computeUpgradeAttestingSet_spec {post : BeaconState preset .pq} {epoch : Epoch}
    {attestingSet : AttestingSet preset}
    (computed : computeUpgradeAttestingSet config post epoch = .ok attestingSet) :
    attestingSet.epoch = epoch ∧
      (∀ index ∈ attestingSet.members, ∃ validator,
        post.validators.data[index.toNat]? = some validator ∧
          isActiveValidator validator epoch = true) ∧
      attestingSet.members.Nodup := by
  unfold computeUpgradeAttestingSet at computed
  obtain ⟨upgradeCore, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidatesNodup, active⟩ := getAttestingCandidates_spec candidatesOk
  obtain ⟨-, coreNodup, -⟩ := computeUpgradeCore_spec coreOk
  have inside : ∀ index ∈ upgradeCore.filter (candidates.contains ·), index ∈ candidates :=
    fun index member => List.contains_iff_mem.mp (List.mem_filter.mp member).2
  obtain ⟨writtenEpoch, writtenInside, writtenNodup⟩ := computeAttestingSet_spec computed inside
  refine ⟨writtenEpoch, fun index member => ?_, writtenNodup ?_ candidatesNodup⟩
  · obtain ⟨validator, found, isActive, -⟩ := active index (writtenInside index member)
    exact ⟨validator, found, isActive⟩
  · exact coreNodup.sublist (List.filter_sublist ..)

/-- The upgrade's writes of the attesting sets give well formed sets.

They start from a ring of empty sets. -/
theorem upgradeAttestingSets_attestingSetsWellFormed {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q)
    (empty : ∀ late : Fork.pq ≤ Fork.pq, p.attestingSets late = Vector.replicate _ default) :
    AttestingSetsWellFormed q := by
  rw [upgradeAttestingSets_eq (upgradeAttestingSets_next ok)] at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨next, nextOk, folded⟩ := bind_ok_iff.mp ok
  -- The empty set of the epoch before the upgrade (spec 48c8fb1c7) keeps the sets well formed.
  have start : AttestingSetsWellFormed middle ∧ getCurrentEpoch middle = getCurrentEpoch p := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · rename_i positive
      obtain ⟨ring, ringOk, middleOk⟩ := bind_ok_iff.mp middleOk
      simp only [pure, Except.pure, Except.ok.injEq] at middleOk
      subst middleOk
      refine ⟨(AttestingSetsWellFormed.of_replicate empty).of_writeCircular ringOk rfl
        (by simp [AttestingSet.members, AttestingSet.empty])
        (by simp [AttestingSet.members, AttestingSet.empty]) ?_, rfl⟩
      -- The epoch before is below the current one, inside the window.
      have one : (1 : UInt64) ≤ getCurrentEpoch p := by
        have := UInt64.lt_iff_toNat_lt.mp positive
        exact UInt64.le_iff_toNat_le.mpr (by simp [GENESIS_EPOCH] at this ⊢; omega)
      rw [UInt64.toNat_sub_of_le _ _ one]
      omega
    · cases middleOk
      exact ⟨AttestingSetsWellFormed.of_replicate empty, rfl⟩
  -- The two epochs written are the current one and the next, inside the window.
  have nextEq := (addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  have inside : ∀ epoch ∈ [getCurrentEpoch p, next],
      epoch.toNat ≤ (getCurrentEpoch p).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    intro epoch member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp only [UInt64.toNat_one] at nextEq <;> omega
  -- Each write keeps the sets well formed and the slot.
  have held : AttestingSetsWellFormed q ∧ getCurrentEpoch q = getCurrentEpoch p := by
    refine foldlM_ok_invariant_of_mem (fun s : BeaconState preset .pq =>
        AttestingSetsWellFormed s ∧ getCurrentEpoch s = getCurrentEpoch p)
      ?_ start folded
    intro s nextEpoch t member ⟨wellFormed, current⟩ step
    obtain ⟨attestingSet, setOk, step⟩ := bind_ok_iff.mp step
    obtain ⟨ring, ringOk, step⟩ := bind_ok_iff.mp step
    simp only [pure, Except.pure, Except.ok.injEq] at step
    subst step
    obtain ⟨setEpoch, setActive, setNodup⟩ := computeUpgradeAttestingSet_spec setOk
    exact ⟨wellFormed.of_writeCircular ringOk setEpoch setNodup setActive
      (current ▸ inside nextEpoch member), current⟩
  exact held.1

/-- A successful upgrade of a merged Heze state splits into its two steps.

The first is the upgrade up to the proposer lookahead.

The second writes the window that `redrawUpgradePtcWindow` draws on its result. -/
theorem upgradeToPqMerged_redraw {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    ∃ mid window, upgradeToPqMergedLookahead config sweepThresholds pre = .ok mid ∧
      redrawUpgradePtcWindow mid = .ok window ∧
      post = { mid with ptcWindow := fun _ => window } := by
  unfold upgradeToPqMerged at ok
  obtain ⟨mid, midOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨window, windowOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  exact ⟨mid, window, midOk, mapError_ok_iff.mp windowOk, ok.symm⟩

/-- The merged upgrade up to the proposer lookahead gives well formed attesting sets. -/
theorem upgradeToPqMergedLookahead_attestingSetsWellFormed {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    (ok : upgradeToPqMergedLookahead config sweepThresholds pre = .ok post) :
    AttestingSetsWellFormed post := by
  unfold upgradeToPqMergedLookahead at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  obtain ⟨committees, committeeOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at committeeOk
  subst committees
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨churn, -, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  -- The lookahead writes no read of a set.
  have held := upgradeAttestingSets_attestingSetsWellFormed setsOk (fun _ => rfl)
  exact ⟨held.nodup, held.inRange, held.active, held.tagged⟩

/-- The upgrade of a merged Heze state gives well formed attesting sets. -/
theorem upgradeToPqMerged_attestingSetsWellFormed {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    AttestingSetsWellFormed post := by
  -- The redraw writes only the window, which no set read sees.
  replace ok := upgradeToPqMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  have held := upgradeToPqMergedLookahead_attestingSetsWellFormed ok
  exact ⟨held.nodup, held.inRange, held.active, held.tagged⟩

/-- The upgrade to PQ gives well formed attesting sets.

Since spec 1747ff569 the upgrade carries both departure queues, and restarts neither. -/
theorem upgradeToPq_attestingSetsWellFormed {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    AttestingSetsWellFormed post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨-, -, merged, -, upgraded⟩ := ok
  have held := upgradeToPqMerged_attestingSetsWellFormed upgraded
  exact ⟨held.nodup, held.inRange, held.active, held.tagged⟩

/-! ## The epoch before the upgrade

PQ `initialize_attesting_sets` at spec 196f71028 writes the set of the epoch before as empty.

That is fork.md:480-493 there.

So a successful read of that epoch after the upgrade is the empty set, for every length of the ring.

When a later write takes its position of the ring, the read fails instead. -/

/-- A successful read of a ring of empty sets is the empty set of the epoch read. -/
theorem getAttestingSet_of_replicate {state : BeaconState preset fork} {late : .pq ≤ fork}
    (empty : state.attestingSets late = Vector.replicate _ default) {epoch : Epoch}
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet state late epoch = .ok attestingSet) :
    attestingSet = .empty epoch := by
  unfold getAttestingSet at read
  rw [empty] at read
  unfold readCircular at read
  dsimp only at read
  by_cases nonzero : preset.ATTESTING_SET_EPOCHS = 0
  · simp [nonzero, bind, Except.bind] at read
  simp only [nonzero, ↓reduceDIte, Vector.getElem_replicate, bind, Except.bind] at read
  split at read
  · rename_i tagged
    simp only [pure, Except.pure, Except.ok.injEq] at read
    subst read
    have zero : (0 : Epoch) = epoch := by
      simpa [AttestingSet.empty, default] using tagged
    subst zero
    rfl
  · simp [throw, throwThe, MonadExceptOf.throw] at read

/-- A write of an upgrade set keeps the slot and each successful read of another epoch. -/
theorem writeUpgradeAttestingSet_keeps {p q : BeaconState preset .pq} {written : Epoch}
    (ok : writeUpgradeAttestingSet config p written = .ok q) :
    q.slot = p.slot ∧ ∀ {read : Epoch}, read ≠ written → ∀ {attestingSet : AttestingSet preset},
      getAttestingSet q (by decide) read = .ok attestingSet →
        getAttestingSet p (by decide) read = .ok attestingSet := by
  unfold writeUpgradeAttestingSet at ok
  obtain ⟨set, setOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨ring, ringOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  refine ⟨rfl, fun {_} other {_} readOk => ?_⟩
  rcases getAttestingSet_of_writeCircular ringOk (computeUpgradeAttestingSet_spec setOk).1
    readOk with ⟨same, -⟩ | old
  · exact absurd same other
  · exact old

/-- After the upgrade's writes, a successful read of the epoch before is the empty set of it.

The upgrade writes that set first, then the sets of its own epoch and the next.

A later write keeps each successful read of another epoch.

So a successful read is the empty set written first, or a read of the initial ring of empty sets.
-/
theorem upgradeAttestingSets_previousSet {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q)
    (empty : ∀ late : Fork.pq ≤ Fork.pq, p.attestingSets late = Vector.replicate _ default)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet q (by decide) (getCurrentEpoch q - 1) = .ok attestingSet) :
    attestingSet = .empty (getCurrentEpoch q - 1) := by
  have room := upgradeAttestingSets_next ok
  rw [upgradeAttestingSets_eq room] at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨next, nextOk, folded⟩ := bind_ok_iff.mp ok
  have nextEq := (addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  simp only [UInt64.toNat_one] at nextEq
  simp only [List.foldlM_cons, List.foldlM_nil] at folded
  obtain ⟨first, firstOk, folded⟩ := bind_ok_iff.mp folded
  obtain ⟨second, secondOk, folded⟩ := bind_ok_iff.mp folded
  simp only [pure, Except.pure, Except.ok.injEq] at folded
  subst folded
  obtain ⟨firstSlot, firstKeeps⟩ := writeUpgradeAttestingSet_keeps firstOk
  obtain ⟨secondSlot, secondKeeps⟩ := writeUpgradeAttestingSet_keeps secondOk
  -- The empty set of the epoch before (spec 48c8fb1c7) is the first write.
  have middleFacts : middle.slot = p.slot ∧ ∀ {set : AttestingSet preset},
      getAttestingSet middle (by decide) (getCurrentEpoch p - 1) = .ok set →
        set = .empty (getCurrentEpoch p - 1) := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · obtain ⟨ring, ringOk, middleOk⟩ := bind_ok_iff.mp middleOk
      simp only [pure, Except.pure, Except.ok.injEq] at middleOk
      subst middleOk
      refine ⟨rfl, fun readMiddle => ?_⟩
      rcases getAttestingSet_of_writeCircular ringOk rfl readMiddle with ⟨-, same⟩ | old
      · exact same
      · exact getAttestingSet_of_replicate (empty _) old
    · cases middleOk
      exact ⟨rfl, fun readMiddle => getAttestingSet_of_replicate (empty _) readMiddle⟩
  have epochEq : getCurrentEpoch second = getCurrentEpoch p := by
    simp only [getCurrentEpoch, secondSlot, firstSlot, middleFacts.1]
  rw [epochEq] at read ⊢
  -- The epoch before is neither the upgrade epoch nor the next.
  have apart : ∀ written : Epoch, (written.toNat = (getCurrentEpoch p).toNat ∨
      written.toNat = (getCurrentEpoch p).toNat + 1) → getCurrentEpoch p - 1 ≠ written := by
    intro written near same
    have nat := congrArg UInt64.toNat same
    have bound := written.toNat_lt
    by_cases zero : (getCurrentEpoch p).toNat = 0
    · have isZero : getCurrentEpoch p = 0 := UInt64.toNat_inj.mp zero
      rw [isZero] at nat
      have wrapped : ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 := by decide
      rw [wrapped] at nat
      omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))] at nat
      simp only [UInt64.toNat_one] at nat
      omega
  exact middleFacts.2 (firstKeeps (apart _ (.inl rfl))
    (secondKeeps (apart next (.inr nextEq)) read))

/-- After the upgrade up to the proposer lookahead, a read of the epoch before is the empty set.

The lookahead writes no set. -/
theorem upgradeToPqMergedLookahead_previousSet {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    (ok : upgradeToPqMergedLookahead config sweepThresholds pre = .ok post)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet post (by decide) (getCurrentEpoch post - 1) = .ok attestingSet) :
    attestingSet = .empty (getCurrentEpoch post - 1) := by
  unfold upgradeToPqMergedLookahead at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  obtain ⟨committees, committeeOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at committeeOk
  subst committees
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨churn, -, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i lookahead _
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  rw [SetsKept.getAttestingSet_eq (SetsKept.of_eq (state := sets)
    (after := { sets with
      consolidationBalanceToConsume := fun _ => churn
      proposerLookahead := fun _ => lookahead }))] at read
  exact upgradeAttestingSets_previousSet setsOk (fun _ => rfl) read

/-- After every successful upgrade to PQ, a read of the epoch before it is its empty set.

The payload timeliness committees that the upgrade draws last write no set. -/
theorem upgradeToPq_previousSet {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet post (by decide) (getCurrentEpoch post - 1) = .ok attestingSet) :
    attestingSet = .empty (getCurrentEpoch post - 1) := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨-, -, merged, -, upgraded⟩ := ok
  obtain ⟨mid, window, midOk, -, rfl⟩ := upgradeToPqMerged_redraw upgraded
  rw [SetsKept.getAttestingSet_eq (SetsKept.of_eq (state := mid)
    (after := { mid with ptcWindow := fun _ => window }))] at read
  exact upgradeToPqMergedLookahead_previousSet midOk read

end EthLib.Consensus
