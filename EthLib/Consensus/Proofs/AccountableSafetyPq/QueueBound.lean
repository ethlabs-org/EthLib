module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod
import EthLib.Consensus.Proofs.Transition.UpgradeActiveExit
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.UpgradeAttestingSets
public import EthLib.Consensus.Proofs.DirectSafety.KeySplit

/-!
# The exits queued at a PQ state, bounded from the run (pq-orbit-swarm task 489)

A core seats a validator only while it has no exit, and keeps it only while it is active.

So every exit that a core member at `x` has queued was booked from PQ, after its first seat.

It lands after the core's epoch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## A core member's exit -/

/-- The cores that a PQ state reads hold only validators of its registry with no exit. -/
private def CoresUnexited (s : BeaconState preset .pq) : Prop :=
  ∀ read attestingSet, getAttestingSet s (Nat.le_refl _) read = .ok attestingSet →
    ∀ index ∈ attestingSet.core.data.toList, ∃ w,
      s.validators.data[index.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH

/-- A ring of default sets holds no core member. -/
private theorem CoresUnexited.of_replicate {s : BeaconState preset .pq}
    (empty : s.attestingSets (Nat.le_refl _) = Vector.replicate _ default) : CoresUnexited s := by
  intro read attestingSet readOk index member
  unfold getAttestingSet at readOk
  rw [empty] at readOk
  unfold readCircular at readOk
  dsimp only at readOk
  by_cases nonzero : preset.ATTESTING_SET_EPOCHS = 0
  · simp [nonzero, bind, Except.bind] at readOk
  simp only [nonzero, ↓reduceDIte, Vector.getElem_replicate, bind, Except.bind] at readOk
  split at readOk
  · simp only [pure, Except.pure, Except.ok.injEq] at readOk
    subst readOk
    change index ∈ (AttestingSet.empty 0 : AttestingSet preset).core.data.toList at member
    simp [AttestingSet.empty] at member
  · simp [throw, throwThe, MonadExceptOf.throw] at readOk

/-- A write of a set whose core has no exit keeps every core read unexited. -/
private theorem CoresUnexited.of_writeCircular {s : BeaconState preset .pq} {epoch : Epoch}
    {written : AttestingSet preset}
    {ring : Vector (AttestingSet preset) preset.ATTESTING_SET_EPOCHS.toNat}
    (computed : writeCircular (s.attestingSets (Nat.le_refl _)) epoch written = .ok ring)
    (writtenEpoch : written.epoch = epoch)
    (writtenCore : ∀ index ∈ written.core.data.toList, ∃ w,
      s.validators.data[index.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH)
    (held : CoresUnexited s) : CoresUnexited { s with attestingSets := fun _ => ring } := by
  intro read attestingSet readOk
  rcases getAttestingSet_of_writeCircular computed writtenEpoch readOk with ⟨-, rfl⟩ | old
  · exact writtenCore
  · exact held read attestingSet old

/-- The upgrade core takes only candidates that are not exiting (`compute_upgrade_core`). -/
private theorem computeUpgradeCore_unexited {s : BeaconState preset .pq}
    {upgradeCore : List ValidatorIndex} (computed : computeUpgradeCore config s = .ok upgradeCore) :
    ∀ index ∈ upgradeCore, ∃ w,
      s.validators.data[index.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  unfold computeUpgradeCore at computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨eligible, eligibleOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨sorted, sortedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  intro index member
  exact mem_nonExiting eligibleOk
    ((sortByCoreRank_perm sortedOk).mem_iff.mp (List.mem_of_mem_take member))

/-- The core of a computed attesting set is the core it was given. -/
private theorem computeAttestingSet_core {s : BeaconState preset .pq} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {attestingSet : AttestingSet preset}
    (computed : computeAttestingSet config s epoch core candidates = .ok attestingSet) :
    attestingSet.core.data.toList = core := by
  unfold computeAttestingSet at computed
  obtain ⟨orbit, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedCore, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedOrbit, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  exact toAttestingSetIndices_ok coreOk

/-- Writing the attesting sets from a ring of default sets, the upgrade keeps the cores unexited. -/
private theorem upgradeAttestingSets_coresUnexited {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q)
    (empty : p.attestingSets (Nat.le_refl _) = Vector.replicate _ default) : CoresUnexited q := by
  rw [upgradeAttestingSets_eq (upgradeAttestingSets_next ok)] at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨next, -, folded⟩ := bind_ok_iff.mp ok
  -- The set of the epoch before the upgrade is empty.
  have start : CoresUnexited middle := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · obtain ⟨ring, ringOk, middleOk⟩ := bind_ok_iff.mp middleOk
      simp only [pure, Except.pure, Except.ok.injEq] at middleOk
      subst middleOk
      refine (CoresUnexited.of_replicate empty).of_writeCircular ringOk rfl ?_
      intro index inCore
      simp [AttestingSet.empty] at inCore
    · cases middleOk
      exact CoresUnexited.of_replicate empty
  refine foldlM_ok_invariant_of_mem (fun s : BeaconState preset .pq => CoresUnexited s)
    ?_ start folded
  intro s nextEpoch t _ unexited step
  obtain ⟨attestingSet, setOk, step⟩ := bind_ok_iff.mp step
  obtain ⟨ring, ringOk, step⟩ := bind_ok_iff.mp step
  simp only [pure, Except.pure, Except.ok.injEq] at step
  subst step
  have setEpoch := (computeUpgradeAttestingSet_spec setOk).1
  refine unexited.of_writeCircular ringOk setEpoch fun index inCore => ?_
  unfold computeUpgradeAttestingSet at setOk
  obtain ⟨upgradeCore, coreOk, setOk⟩ := bind_ok_iff.mp setOk
  obtain ⟨candidates, -, setOk⟩ := bind_ok_iff.mp setOk
  rw [computeAttestingSet_core setOk] at inCore
  exact computeUpgradeCore_unexited coreOk index (List.mem_filter.mp inCore).1

/-- **The cores of the first PQ state hold only validators with no exit.**

The upgrade writes an empty set for the epoch before it.

The sets of the upgrade epoch and the next take their cores from the upgrade core.

That core holds only candidates that are not exiting. -/
theorem upgradeToPq_heldCores_unexited {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    {v : ValidatorIndex}
    (member : v ∈ heldCores (Nat.le_refl _) post) :
    ∃ w, post.validators.data[v.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  have held : CoresUnexited post := by
    simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨epoch, -, vs, -, ⟨builders, payments, withdrawals⟩, -, first, firstOk, moved,
      movedOk, pending, -, partials, -, exited, -, updated, updatedOk, sets, setsOk,
      lookahead, -, window, -, rfl⟩ := ok
    -- Consolidations change balances and the effective balance update changes the registry.
    --
    -- Neither writes the ring that the upgrade starts with.
    have empty : first.attestingSets (by decide) = Vector.replicate _ default := by
      unfold IzarUpgrade.initial at firstOk
      dsimp only at firstOk
      split at firstOk
      · cases firstOk
        rfl
      · cases firstOk
    have kept : moved.attestingSets (by decide) = Vector.replicate _ default := by
      simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
      obtain ⟨_, -, folded⟩ := movedOk
      refine foldlM_ok_invariant (fun s : BeaconState preset .pq =>
        s.attestingSets (by decide) = Vector.replicate _ default) ?_ empty folded
      rintro s ⟨source, target⟩ t held step
      simp only [bind_ok_iff] at step
      obtain ⟨_, -, _, -, step⟩ := step
      split at step
      · simp only [applyConsolidation, bind_ok_iff] at step
        obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := step
        obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
        obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        exact held
      · cases step
        exact held
    have ready : updated.attestingSets (by decide) = Vector.replicate _ default := by
      rw [processEffectiveBalanceUpdates_frame updatedOk]
      exact kept
    have done := upgradeAttestingSets_coresUnexited setsOk ready
    exact done
  -- Each of the three cores that the state holds is one that it reads.
  have of_core : ∀ e, v ∈ heldCore (Nat.le_refl _) post e →
      ∃ w, post.validators.data[v.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
    intro e inCore
    unfold heldCore at inCore
    split at inCore
    · rename_i attestingSet read
      exact held e attestingSet read v (List.mem_toFinset.mp inCore)
    · simp at inCore
  unfold heldCores at member
  rcases Finset.mem_union.mp member with member | next
  · rcases Finset.mem_union.mp member with previous | current
    · exact of_core _ previous
    · exact of_core _ current
  · exact of_core _ next

/-- **The step that enters PQ ends at a state whose cores hold only validators with no exit.**

Its slot runs the upgrades in turn; the upgrade to PQ starts from an Izar state. -/
theorem Step.crossing_heldCores_unexited {m n : ForkedBeaconState preset}
    (step : Step config checks m n) (early : m.fork < .pq)
    (pq : .pq ≤ n.fork) {v : ValidatorIndex} (member : v ∈ heldCores pq n.state) :
    ∃ w, n.state.validators.data[v.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  cases step with
  | block _ _ _ ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact absurd pq (Nat.not_le_of_lt early)
  | slot ok =>
    obtain ⟨advanced, -, upgrades⟩ := bind_ok_iff.mp ok
    have reached := processUpgrades_induction (forked := ⟨m.fork, advanced⟩)
      (property := fun z => ∀ (p : .pq ≤ z.fork), ∀ v ∈ heldCores p z.state,
          ∃ w, z.state.validators.data[v.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH)
      (fun {pre post} _ stepOk p v member => by
        obtain ⟨state, upgraded, rfl, reached, upgradeOk⟩ := upgradeNext_toPq stepOk p
        generalize post.val = q at reached p member ⊢
        subst reached
        exact upgradeToPq_heldCores_unexited upgradeOk member)
      (fun p => absurd p (Nat.not_le_of_lt early)) upgrades
    exact reached pq v member

/-- **(a) A member of a core that a PQ state holds had no exit at a PQ state of the run.**

The first PQ state holds only validators with no exit.

From there an update admits only a validator with no exit, at its input (`coreLedger_joined`).

The state after that update has the input's registry. -/
theorem Run.heldCores_unexited_at {g : ForkedBeaconState preset} {fork : Fork}
    {x : BeaconState preset fork} (genesis : Genesis config checks g) (caps : CapOrder preset)
    (window : RingWindow preset) (pq : .pq ≤ fork)
    (run : Run config checks g ⟨fork, x⟩) {v : ValidatorIndex} (member : v ∈ heldCores pq x) :
    ∃ (m : ForkedBeaconState preset) (pre : Run config checks g m)
      (post : Run config checks m ⟨fork, x⟩), pre.append post = run ∧ .pq ≤ m.fork ∧
        ∃ w, m.state.validators.data[v.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  obtain ⟨m, n, toM, step, rest, split, notPq, nPq⟩ :=
    Run.split_at_flip run (fun s => .pq ≤ s.fork) (Nat.not_le_of_lt early) pq
  obtain ⟨nf, ns⟩ := n
  change .pq ≤ nf at nPq
  -- The first PQ state and `x` are of the last fork.
  obtain rfl : nf = fork := (fork_eq_pq nPq).trans (fork_eq_pq pq).symm
  obtain ⟨updates, ledger, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis (toM.snoc step) rest
  rcases coreLedger_joined window.lookahead ledger member with old | ⟨u, inside, -, w, atU, far⟩
  · obtain ⟨w, found, far⟩ := Step.crossing_heldCores_unexited step
      (Nat.lt_of_not_le notPq) nPq old
    exact ⟨_, toM.snoc step, rest, split.symm, nPq, w, found, far⟩
  · obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    obtain ⟨mid, input, -, -⟩ := ledger.onRun i h
    obtain ⟨k, validatorsEq, -, -, toK, fromK, splitK⟩ := Run.UpdateAt.post window pq input
    refine ⟨⟨_, k⟩, (toM.snoc step).append toK, fromK, ?_, pq, w, ?_, far⟩
    · rw [← Run.append_assoc, splitK, split]
    · show k.validators.data[v.toNat]? = some w
      rw [validatorsEq]
      exact atU

/-- **(b) A member of a core that a state of a run holds exits after that core's epoch.**

From PQ the sets of a reached state are well formed: each member is active at its set's epoch. -/
theorem Run.heldCore_exit_gt {g : ForkedBeaconState preset} {fork : Fork}
    {x : BeaconState preset fork} (genesis : Genesis config checks g) (window : RingWindow preset)
    (pq : .pq ≤ fork) (run : Run config checks g ⟨fork, x⟩) {epoch : Epoch} {v : ValidatorIndex}
    (member : v ∈ heldCore pq x epoch) {w : Validator}
    (read : x.validators.data[v.toNat]? = some w) :
    epoch.toNat < w.exitEpoch.toNat := by
  have sets : AttestingSetsWellFormed x := Run.attestingSetsWellFormed window.seedRoom run
    (.of_lt (by rw [genesis.phase0]; decide) _)
  unfold heldCore at member
  split at member
  · rename_i attestingSet readOk
    have inMembers : v ∈ attestingSet.members := by
      rw [AttestingSet.members_eq_mergeSort]
      exact (List.mergeSort_perm _ _).symm.subset
        (List.mem_append_left _ (List.mem_toFinset.mp member))
    have active := sets.active pq epoch attestingSet readOk v inMembers w read
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact UInt64.lt_iff_toNat_lt.mp active.2
  · simp at member

/-! ## The queued core exits, by position -/

open Classical in
/-- The positions of `x`'s current and next cores whose exit is set and lands by `high + 1`. -/
noncomputable def queuedCorePositions {fork : Fork} (pq : .pq ≤ fork) (x : BeaconState preset fork)
    (high : Nat) : Finset ValidatorIndex :=
  (heldCore pq x (getCurrentEpoch x) ∪ heldCore pq x (getCurrentEpoch x + 1)).filter fun v =>
    ∃ w, x.validators.data[v.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      w.exitEpoch.toNat ≤ high + 1

/-- A key of the core of an epoch is held by a position of that held core. -/
theorem mem_heldCore_of_keysAt_voters {fork : Fork} (pq : .pq ≤ fork)
    {x : BeaconState preset fork} {epoch : Epoch} {k : Cryptography.Bls.BLSPubkey}
    (member : k ∈ keysAt x (justificationVoters x epoch)) :
    ∃ i ∈ heldCore pq x epoch, ∃ u, x.validators.data[i.toNat]? = some u ∧ u.pubkey = k := by
  simp only [keysAt, List.mem_toFinset, List.mem_filterMap] at member
  obtain ⟨i, inVoters, found⟩ := member
  cases read : x.validators.data[i.toNat]? with
  | none => simp [read] at found
  | some u =>
    simp only [read, Option.map_some, Option.some.injEq] at found
    refine ⟨i, ?_, u, read, found⟩
    unfold justificationVoters at inVoters
    unfold heldCore
    simp only [pq, ↓reduceDIte] at inVoters
    split at inVoters
    · rename_i attestingSet readOk
      rw [readOk]
      exact List.mem_toFinset.mpr inVoters
    · simp at inVoters

open Classical in
/-- **With distinct keys, the queued core exits weigh at most their positions' balances.** -/
theorem windowQueuedCoreExitStake_le_positions {fork : Fork} (pq : .pq ≤ fork)
    {x : BeaconState preset fork} (unique : PubkeysDistinct x) (high : Nat) :
    windowQueuedCoreExitStake ⟨fork, x⟩ high ≤
      ∑ v ∈ queuedCorePositions pq x high, positionWeight x v.toNat := by
  let keyAt : ValidatorIndex → Cryptography.Bls.BLSPubkey := fun v =>
    ((x.validators.data[v.toNat]?).map (·.pubkey)).getD default
  -- Each queued key is the key of a queued position.
  have covered : ((refKeys x ∪ nextRefKeys x).filter fun k =>
      ∃ v ∈ x.validators.data.toList, v.pubkey = k ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.exitEpoch.toNat ≤ high + 1) ⊆ (queuedCorePositions pq x high).image keyAt := by
    intro k member
    obtain ⟨inKeys, w, inList, key, set, landed⟩ := Finset.mem_filter.mp member
    have voted : ∃ e, k ∈ keysAt x (justificationVoters x e) ∧
        (e = getCurrentEpoch x ∨ e = getCurrentEpoch x + 1) := by
      rcases Finset.mem_union.mp inKeys with current | next
      · exact ⟨_, (Finset.mem_filter.mp current).1, .inl rfl⟩
      · exact ⟨_, (Finset.mem_filter.mp next).1, .inr rfl⟩
    obtain ⟨e, voters, which⟩ := voted
    obtain ⟨i, held, u, read, keyU⟩ := mem_heldCore_of_keysAt_voters pq voters
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem inList
    have atJ : x.validators.data[j]? = some x.validators.data.toList[j] := by simp
    obtain rfl : i.toNat = j := unique.index_eq read atJ (keyU.trans key.symm)
    have same : x.validators.data.toList[i.toNat] = u := Option.some.inj (atJ.symm.trans read)
    rw [same] at set landed
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨?_, u, read, set, landed⟩, ?_⟩
    · rcases which with rfl | rfl
      · exact Finset.mem_union_left _ held
      · exact Finset.mem_union_right _ held
    · simp [keyAt, read, keyU]
  -- A queued position's key weighs its effective balance.
  have weight : ∀ v ∈ queuedCorePositions pq x high,
      effectiveWeight x (keyAt v) = positionWeight x v.toNat := by
    intro v member
    obtain ⟨u, read, -⟩ := (Finset.mem_filter.mp member).2
    simp only [keyAt, positionWeight, read, Option.map_some, Option.getD_some]
    exact effectiveWeight_of_member unique (by simpa using Array.mem_of_getElem? read)
  unfold windowQueuedCoreExitStake Models.stake
  calc _ ≤ ∑ k ∈ (queuedCorePositions pq x high).image keyAt, effectiveWeight x k :=
        Finset.sum_le_sum_of_subset covered
    _ ≤ ∑ v ∈ queuedCorePositions pq x high, effectiveWeight x (keyAt v) :=
        Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    _ = _ := Finset.sum_congr rfl weight

/-! ## Where a booking lands -/

/-- A call of a queue trace lands no later than the trace's last epoch. -/
theorem DepartureQueueTrace.epoch_le_last {earliest last : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls last left) :
    ∀ call ∈ calls, call.epoch.toNat ≤ last.toNat := by
  induction trace with
  | nil => simp
  | cons call tail ih =>
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · exact tail.start_le_end
    · exact ih c later

/-- **A booking of a run from PQ lands by the later of the end state's two queue epochs.**

Each booking is a call of one of the two queue traces, which end at the end state's queues. -/
theorem Run.departureCharge_epoch_le_queues {fork : Fork} (pq : .pq ≤ fork)
    {x y : BeaconState preset fork} (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    {charge : DepartureCharge} (member : charge ∈ tail.departureCharges) :
    charge.epoch ≤ max (max (y.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
      (y.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat)
      (getCurrentEpoch y).toNat := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨before, after, consolidations, matched, exitCases, consolidationTrace, -, -⟩ :=
    Run.departureCallTraces_seatsLowered tail electra (2 ^ 64) (2 ^ 64) indexable
      (fun _ _ rate _ => (UInt64.toNat_lt rate).le) (fun _ _ _ rate _ => (UInt64.toNat_lt rate).le)
  obtain ⟨-, empty, exitTrace⟩ := exitCases.resolve_right fun ⟨early, _⟩ =>
    absurd (Nat.lt_of_lt_of_le early (Nat.le_trans (by decide) pq)) (Nat.lt_irrefl _)
  subst empty
  rcases matched charge member with ⟨called, inCalls, -, epoch, -⟩ | ⟨atEnd, -⟩
  · rw [← epoch]
    rcases List.mem_append.mp inCalls with inExits | inConsolidations
    · have le := exitTrace.epoch_le_last called.call
        (List.mem_map.mpr ⟨called, by simpa using inExits, rfl⟩)
      exact le_max_of_le_left (le_max_of_le_left le)
    · have le := consolidationTrace.epoch_le_last called.call
        (List.mem_map.mpr ⟨called, inConsolidations, rfl⟩)
      exact le_max_of_le_left (le_max_of_le_right le)
  · exact le_max_of_le_right atEnd

/-! ## The queue bound -/

/-- What the first PQ state's queues carry into `x`'s window: at most a churn and `XE` or `XC`.

The first PQ state is the end of the run's step into PQ, the only step it constrains.

Its queues are Heze's.

A queue counts only while its epoch is past `x`'s; nothing from PQ bounds it a priori. -/
def UpgradeQueuesCarry {g : ForkedBeaconState preset} {fork : Fork} {x : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (exitCap consolidationCap XE XC : ℕ) : Prop :=
  ∀ {m n : ForkedBeaconState preset} (toM : Run config checks g m)
    (step : Step config checks m n) (rest : Run config checks n ⟨fork, x⟩),
    (toM.snoc step).append rest = shared → m.fork < .pq → ∀ pn : .pq ≤ n.fork,
      ((getCurrentEpoch x).toNat <
          (n.state.earliestExitEpoch (Nat.le_trans (by decide) pn)).toNat →
        (n.state.exitBalanceToConsume (Nat.le_trans (by decide) pn)).toNat ≤ exitCap + XE) ∧
      ((getCurrentEpoch x).toNat <
          (n.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pn)).toNat →
        (n.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pn)).toNat ≤
          consolidationCap + XC)

/-- **Queues that drained by `x`'s epoch carry nothing into its window.**

If both of the first PQ state's queue epochs are at most `x`'s, the carry is zero. -/
theorem UpgradeQueuesCarry.of_drained {g : ForkedBeaconState preset} {fork : Fork}
    {x : BeaconState preset fork} {shared : Run config checks g ⟨fork, x⟩}
    (exitCap consolidationCap : ℕ)
    (drained : ∀ {m n : ForkedBeaconState preset} (toM : Run config checks g m)
      (step : Step config checks m n) (rest : Run config checks n ⟨fork, x⟩),
      (toM.snoc step).append rest = shared → m.fork < .pq → ∀ pn : .pq ≤ n.fork,
        (n.state.earliestExitEpoch (Nat.le_trans (by decide) pn)).toNat ≤
            (getCurrentEpoch x).toNat ∧
          (n.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pn)).toNat ≤
            (getCurrentEpoch x).toNat) :
    UpgradeQueuesCarry shared exitCap consolidationCap 0 0 := by
  intro m n toM step rest split early pn
  obtain ⟨exitDrained, consolidationDrained⟩ := drained toM step rest split early pn
  exact ⟨fun late => absurd late (by omega), fun late => absurd late (by omega)⟩


open Classical in
/-- **The exits that `x`'s cores have queued fit the epochs that its queues hold.**

Each was booked from the first PQ state on, at churn reads within `exitCap` and `consolidationCap`.

It lands after `x`'s epoch and by the later of `x`'s two queue epochs.

The queues add one maximal balance each, and what they carried in from before PQ, `XE` and `XC`.

Each position's effective balance at `x` exceeds its booking by at most `r` (task 459's rise). -/
theorem Run.windowQueuedCoreExitStake_le {g : ForkedBeaconState preset} {fork : Fork}
    {x : BeaconState preset fork} (genesis : Genesis config checks g) (caps : CapOrder preset)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (pq : .pq ≤ fork)
    (shared : Run config checks g ⟨fork, x⟩) (clear : NoLegacyKeyCollision shared)
    (exitCap consolidationCap : ℕ)
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      shared.Contains step → .pq ≤ a.fork → ∀ rate : Gwei,
        exitChurnLimit config a.state = .ok rate → rate.toNat ≤ exitCap)
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      shared.Contains step → .pq ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    (XE XC : ℕ)
    (inherited : UpgradeQueuesCarry shared exitCap consolidationCap XE XC)
    (high : Nat) (r : ValidatorIndex → ℕ)
    -- Task 459's rise: a position's balance at `x` above any booking of its exit.
    (rise : ∀ v ∈ queuedCorePositions pq x high, ∀ charge ∈ shared.departureCharges,
      charge.index = v.toNat → positionWeight x v.toNat ≤ charge.amount + r v) :
    windowQueuedCoreExitStake ⟨fork, x⟩ high ≤
      2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        (max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
            (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat -
          (getCurrentEpoch x).toNat) * (exitCap + consolidationCap) +
        (XE + XC) + ∑ v ∈ queuedCorePositions pq x high, r v := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have unique : PubkeysDistinct x :=
    Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis clear
  have positions := windowQueuedCoreExitStake_le_positions pq unique high
  -- Split the run at the step into PQ.
  obtain ⟨m, n, toM, step, rest, split, notPq, nPq⟩ :=
    Run.split_at_flip shared (fun s => .pq ≤ s.fork) (Nat.not_le_of_lt early) pq
  obtain ⟨nf, ns⟩ := n
  change .pq ≤ nf at nPq
  obtain rfl : nf = fork := (fork_eq_pq nPq).trans (fork_eq_pq pq).symm
  have mEarly : m.fork < .pq := Nat.lt_of_not_le notPq
  set post := queuedCorePositions pq x high with postEq
  set H := max (max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
    (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat)
    (getCurrentEpoch x).toNat with hH
  have inShared : ∀ {a b : ForkedBeaconState preset} (st : Step config checks a b),
      rest.Contains st → shared.Contains st := fun st member => by
    rw [split]
    exact (Run.contains_append _ _ _).mpr (.inr member)
  have restPq : ∀ {a b : ForkedBeaconState preset} (st : Step config checks a b),
      rest.Contains st → .pq ≤ a.fork := fun st member => by
    obtain ⟨pre, -, -⟩ := rest.contains_split st member
    exact Nat.le_trans nPq (fork_le_of_chainSteps pre.chainSteps)
  have indexable : ∀ {u w : ForkedBeaconState preset} (st : Step config checks u w),
      rest.Contains st → u.state.RegistryIndexable := fun st member => by
    obtain ⟨pre, -, -⟩ := rest.contains_split st member
    exact (Run.invariant genesis.invariant ((toM.snoc step).append pre)).registryIndexable
  obtain ⟨updates, ledger, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis (toM.snoc step) rest
  -- Each queued position has a booking of the run from PQ, after `x`'s epoch and by `H`.
  have charged : ∀ v ∈ post, ∃ charge ∈ rest.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat < charge.epoch ∧ charge.epoch ≤ H := by
    intro v member
    obtain ⟨inCores, w, read, set, -⟩ := Finset.mem_filter.mp member
    have bound := getCurrentEpoch_succ_lt_farFuture twoSlots x
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    -- The member exits after its core's epoch.
    have after : (getCurrentEpoch x).toNat < w.exitEpoch.toNat := by
      rcases Finset.mem_union.mp inCores with current | next
      · exact Run.heldCore_exit_gt genesis window pq shared current read
      · have gt := Run.heldCore_exit_gt genesis window pq shared next read
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at gt
        omega
    have held : v ∈ heldCores pq x := by
      unfold heldCores
      rcases Finset.mem_union.mp inCores with current | next
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ current)
      · exact Finset.mem_union_right _ next
    -- Its exit was set on the run from PQ: it had none at the first PQ state or at its entry.
    obtain ⟨charge, inRest, index⟩ : ∃ charge ∈ rest.departureCharges,
        charge.index = v.toNat := by
      rcases coreLedger_joined window.lookahead ledger held with old | ⟨u, inside, -, wu, atU, far⟩
      · obtain ⟨w0, found0, far0⟩ := Step.crossing_heldCores_unexited step
          mEarly nPq old
        obtain ⟨c, mem, idx, -⟩ := Run.departure_charge_of_assigned rest v.toNat w0 w found0 read
          far0 set
        exact ⟨c, mem, idx⟩
      · obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
        obtain ⟨mid, input, -, -⟩ := ledger.onRun i h
        obtain ⟨k, validatorsEq, -, -, toK, fromK, splitK⟩ := Run.UpdateAt.post window pq input
        have atK : k.validators.data[v.toNat]? = some wu := by rw [validatorsEq]; exact atU
        obtain ⟨c, mem, idx, -⟩ := Run.departure_charge_of_assigned fromK v.toNat wu w atK read
          far set
        refine ⟨c, ?_, idx⟩
        rw [← splitK, Run.departureCharges_append]
        exact List.mem_append_right _ mem
    refine ⟨charge, inRest, index, ?_, ?_⟩
    · -- The booking lands at the exit that `x` stores.
      obtain ⟨w', read', -, ends⟩ := Run.departureCharge_endpoint rest inRest
      rw [index] at read'
      change x.validators.data[v.toNat]? = some w' at read'
      rw [read] at read'
      cases read'
      rcases ends with same | ⟨startEarly, -⟩
      · omega
      · exact absurd startEarly (Nat.not_lt_of_le (Nat.le_trans (by decide) nPq))
    · exact Run.departureCharge_epoch_le_queues pq rest indexable inRest
  have startLe : (getCurrentEpoch ns).toNat ≤ (getCurrentEpoch x).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  obtain ⟨openE, openC⟩ := inherited toM step rest split.symm mEarly nPq
  obtain ⟨booked, priced, bound⟩ := Run.windowBookings_le_carry genesis caps pq (toM.snoc step) rest
    exitCap consolidationCap
    (fun st member rate ok => exitRates st (inShared st member) (restPq st member) rate ok)
    (fun st member _ rate ok => consolidationRates st (inShared st member) (restPq st member)
      rate ok)
    (getCurrentEpoch x).toNat startLe H post charged XE XC openE openC
  -- Each position's balance at `x` is at most its booking and its rise.
  have risen : ∑ v ∈ post, positionWeight x v.toNat ≤
      Models.stake booked post + ∑ v ∈ post, r v := by
    unfold Models.stake
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v member => ?_
    obtain ⟨charge, inRest, index, amount⟩ := priced v member
    have inSharedCharges : charge ∈ shared.departureCharges := by
      rw [split, Run.departureCharges_append]
      exact List.mem_append_right _ inRest
    have := rise v member charge inSharedCharges index
    omega
  -- The window from `x`'s epoch to `H` holds `H - epoch(x)` epochs of both churns.
  have exitLe := Nat.mul_le_mul_right exitCap (show H + 1 - max
      (ns.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat ((getCurrentEpoch x).toNat + 1) ≤
      H - (getCurrentEpoch x).toNat by omega)
  have consolidationLe := Nat.mul_le_mul_right consolidationCap (show H + 1 - max
      (ns.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat
        ((getCurrentEpoch x).toNat + 1) ≤ H - (getCurrentEpoch x).toNat by omega)
  have count : H - (getCurrentEpoch x).toNat =
      max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
        (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat -
      (getCurrentEpoch x).toNat := by omega
  rw [Nat.mul_add, ← count]
  omega

/-- **The queue bound at a ceiling `A` on the totals from PQ on.**

Each step from PQ reads churns of at most `exitCapAt A` and `consolidationCapAt A`. -/
theorem Run.windowQueuedCoreExitStake_le_ceiling {g : ForkedBeaconState preset} {fork : Fork}
    {x : BeaconState preset fork} (genesis : Genesis config checks g) (caps : CapOrder preset)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (order : ExitChurnOrder config) (pq : .pq ≤ fork)
    (shared : Run config checks g ⟨fork, x⟩) (clear : NoLegacyKeyCollision shared) (A : Gwei)
    (totals : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      shared.Contains step → .pq ≤ a.fork →
        ∀ total, getTotalActiveBalance a.state = .ok total → total.toNat ≤ A.toNat)
    (XE XC : ℕ)
    (inherited : UpgradeQueuesCarry shared (exitCapAt config preset A)
      (consolidationCapAt config preset A) XE XC)
    (high : Nat) (r : ValidatorIndex → ℕ)
    (rise : ∀ v ∈ queuedCorePositions pq x high, ∀ charge ∈ shared.departureCharges,
      charge.index = v.toNat → positionWeight x v.toNat ≤ charge.amount + r v) :
    windowQueuedCoreExitStake ⟨fork, x⟩ high ≤
      2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        (max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
            (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat -
          (getCurrentEpoch x).toNat) *
          (exitCapAt config preset A + consolidationCapAt config preset A) +
        (XE + XC) + ∑ v ∈ queuedCorePositions pq x high, r v :=
  Run.windowQueuedCoreExitStake_le genesis caps window twoSlots pq shared clear _ _
    (fun step member late _ computed =>
      exitChurnLimit_le_exitCapAt order (totals step member late) computed)
    (fun step member late _ computed =>
      consolidationChurnLimit_le_capAt order (totals step member late) computed)
    XE XC inherited high r rise

/-- **At `pinCoreTotal` the totals from PQ on need no premise.**

Every state from PQ reads at most `pinCoreTotal` (`pinCoreTotal_bounds`). -/
theorem Run.windowQueuedCoreExitStake_le_pin {g : ForkedBeaconState preset} {fork : Fork}
    {x : BeaconState preset fork} (genesis : Genesis config checks g) (caps : CapOrder preset)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset) (pq : .pq ≤ fork)
    (shared : Run config checks g ⟨fork, x⟩) (clear : NoLegacyKeyCollision shared)
    (XE XC : ℕ)
    (inherited : UpgradeQueuesCarry shared (pinExitChurn config preset)
      (pinConsolidationChurn config preset) XE XC)
    (high : Nat) (r : ValidatorIndex → ℕ)
    (rise : ∀ v ∈ queuedCorePositions pq x high, ∀ charge ∈ shared.departureCharges,
      charge.index = v.toNat → positionWeight x v.toNat ≤ charge.amount + r v) :
    windowQueuedCoreExitStake ⟨fork, x⟩ high ≤
      2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        (max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
            (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat -
          (getCurrentEpoch x).toNat) *
          (pinExitChurn config preset + pinConsolidationChurn config preset) +
        (XE + XC) + ∑ v ∈ queuedCorePositions pq x high, r v :=
  Run.windowQueuedCoreExitStake_le_ceiling genesis caps window twoSlots order pq shared clear
    (pinCoreTotal config preset)
    (fun step member late => by
      obtain ⟨pre, -, -⟩ := shared.contains_split step member
      exact fun _ ok => pinCoreTotal_bounds genesis caps fits late pre ok)
    XE XC inherited high r rise

/-- The bound on the core exits queued at `x`, at a ceiling `A`, a carry `X` and a rise `R`.

The held epochs are read to the later queue opening, which is no earlier than its stored epoch. -/
def queueBoundAt (x : ForkedBeaconState preset) (A : Gwei) (X R : Nat) : Nat :=
  2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    (max (openExitEpoch x) (openConsolidationEpoch x) - (getCurrentEpoch x.state).toNat) *
      (exitCapAt config preset A + consolidationCapAt config preset A) + X + R

/-- **The queue bound at a ceiling `A`, for a PQ state of a run from genesis.**

The rise `r` of all of `x`'s current and next core positions sums to at most `R`. -/
theorem Run.windowQueuedCoreExitStake_le_queueBoundAt {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (order : ExitChurnOrder config)
    (upgraded : PqInSharedPrefix x) (shared : Run config checks g x)
    (clear : NoLegacyKeyCollision shared) (A : Gwei)
    (totals : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      shared.Contains step → .pq ≤ a.fork →
        ∀ total, getTotalActiveBalance a.state = .ok total → total.toNat ≤ A.toNat)
    (XE XC : ℕ)
    (inherited : UpgradeQueuesCarry shared (exitCapAt config preset A)
      (consolidationCapAt config preset A) XE XC)
    (r : ValidatorIndex → ℕ) (R : ℕ)
    (rise : ∀ v ∈ heldCore upgraded x.state (getCurrentEpoch x.state) ∪
        heldCore upgraded x.state (getCurrentEpoch x.state + 1),
      ∀ charge ∈ shared.departureCharges, charge.index = v.toNat →
        positionWeight x.state v.toNat ≤ charge.amount + r v)
    (riseSum : ∑ v ∈ heldCore upgraded x.state (getCurrentEpoch x.state) ∪
        heldCore upgraded x.state (getCurrentEpoch x.state + 1), r v ≤ R)
    (high : Nat) :
    windowQueuedCoreExitStake x high ≤ queueBoundAt (config := config) x A (XE + XC) R := by
  classical
  obtain ⟨fork, x⟩ := x
  have pq : .pq ≤ fork := upgraded
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have bound := Run.windowQueuedCoreExitStake_le_ceiling genesis caps window twoSlots order pq
    shared clear A totals XE XC inherited high r
    (fun v member => rise v (Finset.mem_filter.mp member).1)
  -- The queued positions are core positions, and each stored epoch is at most its opening.
  have subset : ∑ v ∈ queuedCorePositions pq x high, r v ≤ R :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans riseSum
  have held := Nat.mul_le_mul_right
    (exitCapAt config preset A + consolidationCapAt config preset A)
    (show max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
        (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat -
        (getCurrentEpoch x).toNat ≤
      max (openExitEpoch ⟨fork, x⟩) (openConsolidationEpoch ⟨fork, x⟩) -
        (getCurrentEpoch x).toNat by
      unfold openExitEpoch openConsolidationEpoch
      simp only [electra, ↓reduceDIte]
      omega)
  unfold queueBoundAt
  dsimp only at riseSum ⊢
  omega

end EthLib.Consensus.DirectSafety
