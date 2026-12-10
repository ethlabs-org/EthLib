module

public import EthLib.Consensus.Proofs.Transition.RunAttestingSets

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A set records the size of its candidate pool and draws as many members as fit. -/
theorem computeAttestingSet_orbitSizes {state : BeaconState preset fork} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {set : AttestingSet preset}
    (ok : computeAttestingSet config state epoch core candidates = .ok set) :
    set.orbitCandidateCount.toNat = (candidates.filter (!core.contains ·)).length ∧
      set.orbit.data.size = min config.ORBIT_SIZE.toNat set.orbitCandidateCount.toNat := by
  simp only [computeAttestingSet, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨orbit, drawn, _, _, stored, storedOk, count, countOk, rfl⟩ := ok
  have size := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp countOk)).2
  refine ⟨size, ?_⟩
  change stored.data.size = min _ count.toNat
  rw [← Array.length_toList, toAttestingSetIndices_ok storedOk, size]
  simp only [computeOrbit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at drawn
  obtain ⟨_, _, _, _, _, sampled, rfl⟩ := drawn
  simpa using mapM_ok_length sampled

/-- Every successful read has the size of a computed draw, and the registry covers the pool. -/
def OrbitSizes (config : Config) (state : BeaconState preset fork) : Prop :=
  ∀ pq epoch set, getAttestingSet state pq epoch = .ok set →
    set.orbitCandidateCount.toNat ≤ state.validators.data.size ∧
      set.orbit.data.size = min config.ORBIT_SIZE.toNat set.orbitCandidateCount.toNat

private theorem size_of_draw {state source : BeaconState preset fork} {e : Epoch}
    {core candidates : List ValidatorIndex} {set : AttestingSet preset}
    (listed : getAttestingCandidates state e = .ok candidates)
    (drawn : computeAttestingSet config source e core candidates = .ok set) :
    set.orbitCandidateCount.toNat ≤ state.validators.data.size ∧
      set.orbit.data.size = min config.ORBIT_SIZE.toNat set.orbitCandidateCount.toNat := by
  obtain ⟨count, size⟩ := computeAttestingSet_orbitSizes drawn
  refine ⟨?_, size⟩
  rw [count]
  apply Nat.le_trans (List.length_filter_le ..)
  unfold getAttestingCandidates at listed
  obtain ⟨-, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp (mapError_ok_iff.mp listed)
  rw [List.length_map]
  exact Nat.le_trans (List.length_filterMap_le ..) (by simp)

private theorem OrbitSizes.write {s : BeaconState preset fork} (old : OrbitSizes config s)
    {pq : .pq ≤ fork} {e : Epoch} {set : AttestingSet preset} {ring}
    (ok : writeCircular (s.attestingSets pq) e set = .ok ring) (tag : set.epoch = e)
    (valid : set.orbitCandidateCount.toNat ≤ s.validators.data.size ∧
      set.orbit.data.size = min config.ORBIT_SIZE.toNat set.orbitCandidateCount.toNat) :
    OrbitSizes config {s with attestingSets := fun _ => ring} := by
  intro late epoch held read
  rcases getAttestingSet_of_writeCircular ok tag read with ⟨-, rfl⟩ | prior
  · exact valid
  · exact old late epoch held prior

private theorem OrbitSizes.update {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (ok : processAttestingSetUpdate config s pq = .ok t) (old : OrbitSizes config s) :
    OrbitSizes config t := by
  simp only [processAttestingSetUpdate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨e, -, candidates, listed, ⟨mid, core⟩, coreOk, set, drawn, ring, written, rfl⟩ := ok
  obtain ⟨⟨credit, rfl⟩, -, inside⟩ := updateCore_spec coreOk
  exact OrbitSizes.write (s := {s with coreEntryBalance := fun _ => credit}) old written
    (computeAttestingSet_spec drawn inside).1 (size_of_draw listed drawn)

private theorem upgrade_sizes {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q)
    (empty : ∀ late, p.attestingSets late = Vector.replicate _ default) : OrbitSizes config q := by
  have initial : OrbitSizes config p := by
    intro late e set read
    unfold getAttestingSet at read
    rw [empty late] at read
    unfold readCircular at read
    dsimp only at read
    by_cases zero : preset.ATTESTING_SET_EPOCHS = 0
    · simp [zero, bind, Except.bind] at read
    simp only [zero, ↓reduceDIte, Vector.getElem_replicate, bind, Except.bind] at read
    split at read
    · cases read
      exact ⟨Nat.zero_le _, (Nat.min_zero _).symm⟩
    · cases read
  unfold upgradeAttestingSets at ok
  obtain ⟨middle, prev, _, -, folded⟩ := (by simpa only [bind_ok_iff] using ok)
  have start : OrbitSizes config middle := by
    unfold writeUpgradePreviousSet at prev
    dsimp only at prev
    split at prev
    · obtain ⟨ring, written, prev⟩ := bind_ok_iff.mp prev
      cases prev
      exact initial.write written rfl ⟨Nat.zero_le _, (Nat.min_zero _).symm⟩
    · cases prev; exact initial
  refine foldlM_ok_invariant_of_mem (OrbitSizes config) ?_ start folded
  intro s epoch t _ old step
  obtain ⟨set, drawn, ring, written, eq⟩ :=
    (by simpa only [writeUpgradeAttestingSet, bind_ok_iff] using step)
  cases eq
  apply old.write written (computeUpgradeAttestingSet_spec drawn).1
  simp only [computeUpgradeAttestingSet, bind_ok_iff] at drawn
  obtain ⟨_, listed, _, -, drawn⟩ := drawn
  exact size_of_draw listed drawn

private theorem upgradeToPq_sizes {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) : OrbitSizes config post := by
  simp only [upgradeToPq, bind_ok_iff] at ok
  obtain ⟨_, -, mid, upgraded, restarted⟩ := ok
  unfold restartDepartureQueues at restarted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at restarted
  obtain ⟨_, -, _, -, _, -, rfl⟩ := restarted
  unfold upgradeToPqMerged at upgraded
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
  dsimp only at upgraded
  split at upgraded
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
  simp only [pure, Except.pure, bind, Except.bind] at upgraded
  split at upgraded
  · cases upgraded
  rename_i sets setsOk
  split at upgraded
  · cases upgraded
  cases upgraded
  rw [liftAccessor, mapError_ok_iff] at setsOk
  -- The lookahead written after the sets reads no set.
  have held := upgrade_sizes setsOk (fun _ => rfl)
  exact fun late e set read => held late e set read

private theorem OrbitSizes.kept {s t : BeaconState preset fork} (old : OrbitSizes config s)
    (sets : SetsKept s t) (grow : s.validators.data.size ≤ t.validators.data.size) :
    OrbitSizes config t := by
  intro pq e set read
  rw [sets.getAttestingSet_eq] at read
  obtain ⟨bound, size⟩ := old pq e set read
  exact ⟨Nat.le_trans bound grow, size⟩

private theorem OrbitSizes.epoch {s t : BeaconState preset fork} (old : OrbitSizes config s)
    (pq : .pq ≤ fork) (ok : processEpoch config checks s = .ok t) : OrbitSizes config t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨_, _, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate ok
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  apply OrbitSizes.kept (OrbitSizes.update edge (old.kept _ (stepKeeps_epochTrace altair head).1))
      _ (stepKeeps_epochTrace altair tail).1
  all_goals first | apply head.transport SetsKept SetsKept.refl (fun a b => a.trans b)
                  | apply tail.transport SetsKept SetsKept.refl (fun a b => a.trans b)
  all_goals exact fun k mem _ _ act =>
    setsKept_epochStage (fun eq => by subst eq; exact absurd mem (by decide)) act

private theorem OrbitSizes.slot {s t : BeaconState preset fork} (old : OrbitSizes config s)
    (pq : .pq ≤ fork) (ok : advanceSlot config checks s = .ok t) : OrbitSizes config t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : OrbitSizes config run.cached := old.kept (by rw [cachedEq]; exact .of_eq)
    (by rw [cachedEq]; exact Nat.le_refl _)
  have epoched : OrbitSizes config run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact cached.epoch pq epochedOk
    · exact same ▸ cached
  exact epoched.kept (t := run.result) .of_eq (Nat.le_refl _)

private theorem OrbitSizes.step {x y : ForkedBeaconState preset} (old : OrbitSizes config x.state)
    (step : Step config checks x y) : OrbitSizes config y.state := by
  by_cases late : Fork.pq ≤ y.fork
  case neg => exact fun pq => (late pq).elim
  by_cases early : Fork.pq ≤ x.fork
  · cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) early upgraded
      exact old.slot early advancedOk
    | block engine signed due computed =>
      have chain := Step.chainStep (.block engine signed due computed)
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at sets
      exact old.kept sets chain.registryGrows
  · cases step with
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      exact processUpgrades_induction (property := fun u => OrbitSizes config u.state)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, _, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]; exact upgradeToPq_sizes ok
          · exact fun pq => (crossed pq).elim)
        (forked := ⟨x.fork, advanced⟩) (fun pq => (early pq).elim) upgraded
    | block => exact absurd late early

/-- Starting before PQ, every orbit read along a run has the size of its draw. -/
theorem Run.orbitSizes {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (before : x.fork < .pq) : OrbitSizes config y.state := by
  induction run with
  | nil => exact fun pq => (Nat.not_le_of_lt before pq).elim
  | snoc _ step held => exact held.step step

/-- With at least two seats, a reachable singleton drew its whole pool. -/
theorem OrbitSizes.singleton {s : BeaconState preset fork} (sizes : OrbitSizes config s)
    (room : 2 ≤ config.ORBIT_SIZE.toNat) {pq epoch set}
    (read : getAttestingSet s pq epoch = .ok set)
    (one : set.orbit.data.size = 1) : set.orbitCandidateCount.toNat = 1 := by
  have := (sizes pq epoch set read).2
  omega

/-- The mainnet configuration has at least two seats in an orbit. -/
theorem Config.mainnet_orbitRoom : 2 ≤ Config.mainnet.ORBIT_SIZE.toNat := by decide

/-- The minimal configuration has at least two seats in an orbit. -/
theorem Config.minimal_orbitRoom : 2 ≤ Config.minimal.ORBIT_SIZE.toNat := by decide

end EthLib.Consensus
