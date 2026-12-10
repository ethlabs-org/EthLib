module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Transition.UpgradePq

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
  unfold processAttestingSetUpdate at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := updateCore_spec coreOk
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
  obtain ⟨upgradeCandidates, upgradeCandidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨entrants, entrantsOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidatesNodup, active⟩ := getAttestingCandidates_spec candidatesOk
  obtain ⟨upgradeNodup, -⟩ := getAttestingCandidates_spec upgradeCandidatesOk
  let core := (entrants.take config.CORE_SIZE.toNat).filter (candidates.contains ·)
  have perm := List.mergeSort_perm core (fun a b => decide (a ≤ b))
  have inside : ∀ index ∈ core.mergeSort, index ∈ candidates := fun index member =>
    List.contains_iff_mem.mp (List.mem_filter.mp (perm.mem_iff.mp member)).2
  obtain ⟨writtenEpoch, writtenInside, writtenNodup⟩ := computeAttestingSet_spec computed inside
  refine ⟨writtenEpoch, fun index member => ?_, writtenNodup ?_ candidatesNodup⟩
  · obtain ⟨validator, found, isActive, -⟩ := active index (writtenInside index member)
    exact ⟨validator, found, isActive⟩
  · exact perm.nodup_iff.mpr (((getCoreEntrants_nodup entrantsOk upgradeNodup).sublist
      (List.take_sublist _ _)).sublist (List.filter_sublist ..))

/-- The upgrade's writes of the attesting sets give well formed sets.

They start from a ring of empty sets. -/
theorem upgradeAttestingSets_attestingSetsWellFormed {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q)
    (empty : ∀ late : Fork.pq ≤ Fork.pq, p.attestingSets late = Vector.replicate _ default) :
    AttestingSetsWellFormed q := by
  unfold upgradeAttestingSets at ok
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

/-- The upgrade of a merged Heze state gives well formed attesting sets. -/
theorem upgradeToPqMerged_attestingSetsWellFormed {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    AttestingSetsWellFormed post := by
  unfold upgradeToPqMerged at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i sets setsOk
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  -- The lookahead writes no read of a set.
  have held := upgradeAttestingSets_attestingSetsWellFormed setsOk (fun _ => rfl)
  exact ⟨held.nodup, held.inRange, held.active, held.tagged⟩

/-- The upgrade to PQ gives well formed attesting sets.

The restart of the departure queues writes no read of a set. -/
theorem upgradeToPq_attestingSetsWellFormed {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    AttestingSetsWellFormed post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨merged, -, mid, upgraded, restarted⟩ := ok
  have held := upgradeToPqMerged_attestingSetsWellFormed upgraded
  unfold restartDepartureQueues at restarted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at restarted
  obtain ⟨_, -, _, -, _, -, rfl⟩ := restarted
  exact ⟨held.nodup, held.inRange, held.active, held.tagged⟩

end EthLib.Consensus
