module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Transition.UpgradePq

/-!
# Proofs: the attesting sets that the upgrade to PQ writes

The upgrade starts the ring with empty sets, so its sets are well formed.

It then writes the sets of the upgrade epoch and the next, each from the candidates of its epoch.

Each written member is a candidate, so a validator of the registry active at the set's epoch.

The core and the orbit repeat no member when the registered indices repeat none.

So the upgrade gives `AttestingSetsWellFormed` when the registered indices repeat none.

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
  by_cases early : read < state.forkVersions.epoch
  · simp only [early, ↓reduceIte] at readOk ⊢
    exact .inr readOk
  simp only [early, ↓reduceIte] at readOk ⊢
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

The set must be of its epoch, repeat no member, and hold validators active at that epoch. -/
theorem AttestingSetsWellFormed.of_writeCircular {state : BeaconState preset fork}
    {late : .pq ≤ fork} {epoch : Epoch} {written : AttestingSet preset}
    {ring : Vector (AttestingSet preset) preset.ATTESTING_SET_EPOCHS.toNat}
    (computed : writeCircular (state.attestingSets late) epoch written = .ok ring)
    (writtenEpoch : written.epoch = epoch) (writtenNodup : written.members.Nodup)
    (writtenActive : ∀ index ∈ written.members, ∃ validator,
      state.validators.data[index.toNat]? = some validator ∧
        isActiveValidator validator epoch = true)
    (wellFormed : AttestingSetsWellFormed state) :
    AttestingSetsWellFormed { state with attestingSets := fun _ => ring } := by
  refine ⟨fun pq read attestingSet readOk => ?_, fun pq read attestingSet readOk => ?_,
    fun pq read attestingSet readOk => ?_⟩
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

/-- A ring of empty sets is well formed: every set read from it has no member. -/
theorem AttestingSetsWellFormed.of_replicate {state : BeaconState preset fork}
    (empty : ∀ late : .pq ≤ fork, state.attestingSets late = Vector.replicate _ default) :
    AttestingSetsWellFormed state := by
  have members : ∀ (late : .pq ≤ fork) (read : Epoch) (attestingSet : AttestingSet preset),
      getAttestingSet state late read = .ok attestingSet → attestingSet.members = [] := by
    intro late read attestingSet readOk
    unfold getAttestingSet at readOk
    rw [empty late] at readOk
    split at readOk
    · simp only [pure, Except.pure, Except.ok.injEq] at readOk
      subst readOk
      simp [AttestingSet.members, AttestingSet.empty]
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
    fun late read attestingSet readOk => ?_⟩
  all_goals rw [members late read attestingSet readOk]
  all_goals simp

/-! ## The sets of the upgrade -/

/-- The entrants of a core repeat no index when the candidates repeat none. -/
theorem getCoreEntrants_nodup {state : BeaconState preset fork}
    {core candidates entrants : List ValidatorIndex}
    (computed : getCoreEntrants state core candidates = .ok entrants)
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
    simp only [pure, Except.pure, Except.ok.injEq] at step
    split at step
    · cases step
      rfl
    · cases step

/-- An attesting set of the upgrade is of its epoch, and holds candidates of that epoch.

Each is a validator of the registry active at the epoch.

The set repeats no member when the registered indices repeat none. -/
theorem computeUpgradeAttestingSet_spec {post : BeaconState preset .pq} {epoch : Epoch}
    {attestingSet : AttestingSet preset}
    (computed : computeUpgradeAttestingSet config post epoch = .ok attestingSet) :
    attestingSet.epoch = epoch ∧
      (∀ index ∈ attestingSet.members, ∃ validator,
        post.validators.data[index.toNat]? = some validator ∧
          isActiveValidator validator epoch = true) ∧
      (((post.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).Nodup →
        attestingSet.members.Nodup) := by
  unfold computeUpgradeAttestingSet at computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨entrants, entrantsOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨sublist, active⟩ := getAttestingCandidates_spec candidatesOk
  have perm := List.mergeSort_perm (entrants.take config.CORE_SIZE.toNat)
    (fun a b => decide (a ≤ b))
  have inside : ∀ index ∈ (entrants.take config.CORE_SIZE.toNat).mergeSort, index ∈ candidates :=
    fun index member =>
      mem_of_getCoreEntrants entrantsOk index (List.mem_of_mem_take (perm.mem_iff.mp member))
  obtain ⟨writtenEpoch, writtenInside, writtenNodup⟩ := computeAttestingSet_spec computed inside
  refine ⟨writtenEpoch, fun index member => active index (writtenInside index member),
    fun registered => writtenNodup ?_ ?_⟩
  · have candidatesNodup := registered.sublist sublist
    exact perm.nodup_iff.mpr
      ((getCoreEntrants_nodup entrantsOk candidatesNodup).sublist (List.take_sublist _ _))
  · exact registered.sublist sublist

/-- The upgrade of a merged Heze state gives well formed attesting sets.

It needs registered indices without repeats. -/
theorem upgradeToPqMerged_attestingSetsWellFormed {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post)
    (registered :
      ((pre.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).Nodup) :
    AttestingSetsWellFormed post := by
  unfold upgradeToPqMerged at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, written, foldOk, _, _, drawn⟩ := ok
    subst drawn
    -- Each write keeps the sets well formed and the registrations.
    have held : AttestingSetsWellFormed written ∧
        ((written.validatorPqRegistrations (by decide)).data.toList.map
          (·.validatorIndex)).Nodup := by
      refine foldlM_ok_invariant (fun s : BeaconState preset .pq => AttestingSetsWellFormed s ∧
          ((s.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).Nodup)
        ?_ (⟨AttestingSetsWellFormed.of_replicate fun _ => rfl, registered⟩ : _ ∧ _) foldOk
      intro s nextEpoch t ⟨wellFormed, distinct⟩ step
      obtain ⟨attestingSet, setOk, step⟩ := bind_ok_iff.mp step
      obtain ⟨ring, ringOk, step⟩ := bind_ok_iff.mp step
      simp only [Except.ok.injEq] at step
      subst step
      obtain ⟨setEpoch, setActive, setNodup⟩ := computeUpgradeAttestingSet_spec setOk
      exact ⟨wellFormed.of_writeCircular ringOk setEpoch (setNodup distinct) setActive, distinct⟩
    exact ⟨held.1.nodup, held.1.inRange, held.1.active⟩
  · simp [liftSsz, bind, Except.bind, Except.mapError] at ok

/-- The merge of consolidation entries keeps the registered indices without repeats.

Its loops write balances and validators only, and it then drops the consolidation entries. -/
theorem mergeConsolidationRegistrations_registered_nodup
    {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    (registered :
      ((pre.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).Nodup) :
    ((merged.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).Nodup := by
  unfold mergeConsolidationRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨epoch, -, ok⟩ := ok
  obtain ⟨⟨first, targetOf⟩, firstFold, ok⟩ := ok
  obtain ⟨second, secondFold, ok⟩ := ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  have one : first.validatorPqRegistrations (by decide) =
      pre.validatorPqRegistrations (by decide) := by
    refine foldlM_ok_invariant
      (fun (bt : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) =>
        bt.1.validatorPqRegistrations (by decide) = pre.validatorPqRegistrations (by decide))
      ?_ (b := (pre, [])) rfl firstFold
    intro ⟨b, t⟩ registration ⟨b', t'⟩ frame step
    dsimp only at frame step ⊢
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals try exact frame
    all_goals
      try (obtain ⟨_, set⟩ := increaseBalance_ok ‹increaseBalance _ _ _ = _›
           obtain ⟨_, rfl⟩ := setBalance_ok set
           clear set)
      try (obtain ⟨_, rfl⟩ := setBalance_ok ‹BeaconState.setBalance _ _ _ = _›)
      try (obtain ⟨_, rfl⟩ := setValidator_ok ‹BeaconState.setValidator _ _ _ = _›)
    all_goals exact frame
  have two : second.validatorPqRegistrations (by decide) =
      first.validatorPqRegistrations (by decide) := by
    refine foldlM_ok_invariant (fun b : BeaconState preset .hegota =>
        b.validatorPqRegistrations (by decide) = first.validatorPqRegistrations (by decide))
      ?_ rfl secondFold
    intro b target b' frame step
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | exact absurd step (by simp [throw, throwThe, MonadExceptOf.throw])
      | (obtain ⟨_, rfl⟩ := setValidator_ok step
         exact frame)
  -- The kept entries are a sublist of the registrations.
  have same := two.trans one
  refine (registered.sublist ?_)
  rw [← same]
  simp only [Array.toList_filter]
  exact List.filter_sublist.map _

/-- The upgrade to PQ gives well formed attesting sets, when the registered indices repeat none.

The merge keeps the registered indices without repeats.

The restart of the departure queues writes no read of a set. -/
theorem upgradeToPq_attestingSetsWellFormed {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (registered :
      ((pre.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).Nodup) :
    AttestingSetsWellFormed post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨merged, computed, mid, upgraded, restarted⟩ := ok
  have held := upgradeToPqMerged_attestingSetsWellFormed upgraded
    (mergeConsolidationRegistrations_registered_nodup (mapError_ok_iff.mp computed) registered)
  unfold restartDepartureQueues at restarted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at restarted
  obtain ⟨_, -, _, -, _, -, rfl⟩ := restarted
  exact ⟨held.nodup, held.inRange, held.active⟩

end EthLib.Consensus
