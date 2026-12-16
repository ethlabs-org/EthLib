module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod
import EthLib.Consensus.Proofs.Transition.UpgradeActiveExit
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.UpgradeAttestingSets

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

/-- **The cores of the first PQ state hold only validators with no exit.**

Each member is active at its core's epoch, no earlier than the upgrade epoch's previous one.

The epoch before the upgrade holds an empty set, and the upgrade keeps no exit of an active one. -/
theorem upgradeToPq_heldCores_unexited {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (eligible : RegisteredValidatorsEligible.Eligible pre (by decide))
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {v : ValidatorIndex}
    (member : v ∈ heldCores (Nat.le_refl _) post) :
    ∃ w, post.validators.data[v.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  have sets := upgradeToPq_attestingSetsWellFormed ok
  have size := upgradeToPq_validators_size ok
  -- A member of a core held from the upgrade epoch on has no exit.
  have of_core : ∀ e, v ∈ heldCore (Nat.le_refl _) post e → getCurrentEpoch post ≤ e →
      ∃ w, post.validators.data[v.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
    intro e held late
    unfold heldCore at held
    split at held
    · rename_i attestingSet read
      have inMembers : v ∈ attestingSet.members := by
        rw [AttestingSet.members_eq_mergeSort]
        exact (List.mergeSort_perm _ _).symm.subset
          (List.mem_append_left _ (List.mem_toFinset.mp held))
      have inRange := sets.inRange (Nat.le_refl _) e attestingSet read v inMembers
      have found := Array.getElem?_eq_getElem inRange
      have active := sets.active (Nat.le_refl _) e attestingSet read v inMembers _ found
      have before := Array.getElem?_eq_getElem (size ▸ inRange)
      exact ⟨_, found,
        (upgradeToPq_exit_far_of_active_from ok eligible before found late active).2⟩
    · simp at held
  unfold heldCores at member
  rcases Finset.mem_union.mp member with member | next
  · rcases Finset.mem_union.mp member with previous | current
    · -- The epoch before the upgrade holds the empty set.
      unfold heldCore at previous
      split at previous
      · rename_i attestingSet read
        rw [upgradeToPq_previousSet ok read] at previous
        simp [AttestingSet.empty] at previous
      · simp at previous
    · exact of_core _ current (UInt64.le_refl _)
  · -- With two slots an epoch, the next epoch does not wrap.
    have room := getCurrentEpoch_succ_lt_farFuture twoSlots post
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    exact of_core _ next (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega))

/-- **The step that enters PQ ends at a state whose cores hold only validators with no exit.**

Its slot runs the upgrades in turn; the upgrade to PQ starts from an eligible Heze state. -/
theorem Step.crossing_heldCores_unexited {g m n : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (toM : Run config checks g m) (step : Step config checks m n) (early : m.fork < .pq)
    (pq : .pq ≤ n.fork) {v : ValidatorIndex} (member : v ∈ heldCores pq n.state) :
    ∃ w, n.state.validators.data[v.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  cases step with
  | block _ _ _ ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact absurd pq (Nat.not_le_of_lt early)
  | slot ok =>
    obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
    have reached := processUpgrades_induction (forked := ⟨m.fork, advanced⟩)
      (property := fun z =>
        (∀ (h : .hegota ≤ z.fork) (e : z.fork < .pq), RegisteredValidatorsEligible z.state ⟨h, e⟩) ∧
        ∀ (p : .pq ≤ z.fork), ∀ v ∈ heldCores p z.state,
          ∃ w, z.state.validators.data[v.toNat]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH)
      (fun {pre post} held stepOk => by
        refine ⟨fun h e => upgradeNext_registeredEligible stepOk h e, fun p v member => ?_⟩
        obtain ⟨state, upgraded, rfl, reached, upgradeOk⟩ := upgradeNext_toPq stepOk p
        have eligible := (held.1 (Nat.le_refl _) (show Fork.hegota < Fork.pq by decide)).eligible
        generalize post.val = q at reached p member ⊢
        subst reached
        exact upgradeToPq_heldCores_unexited upgradeOk eligible twoSlots member)
      ⟨fun h e => advanceSlot_registeredEligible slot (Run.registeredEligible toM genesis h early),
        fun p => absurd p (Nat.not_le_of_lt early)⟩ upgrades
    exact reached.2 pq v member

/-- **(a) A member of a core that a PQ state holds had no exit at a PQ state of the run.**

The first PQ state holds only validators with no exit.

From there an update admits only a validator with no exit, at its input (`coreLedger_joined`).

The state after that update has the input's registry. -/
theorem Run.heldCores_unexited_at {g : ForkedBeaconState preset} {fork : Fork}
    {x : BeaconState preset fork} (genesis : Genesis config checks g) (caps : CapOrder preset)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (pq : .pq ≤ fork)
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
  · obtain ⟨w, found, far⟩ := Step.crossing_heldCores_unexited genesis twoSlots toM step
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

end EthLib.Consensus.DirectSafety
