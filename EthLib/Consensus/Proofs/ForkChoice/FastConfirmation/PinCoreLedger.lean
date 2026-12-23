module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# The core ledger of each branch of the PQ pin, from the run

From PQ, `PinCoreLedgerLaw` holds on every run from genesis (leaf L8(i′) of the pin).

A branch runs from the split state `S` to a last state `L`.

Its ledger is `Run.CoreLedger` of the run from `S` to a state in the epoch before `L`'s.

So the last of its updates writes `L`'s current core, and none writes `L`'s next core.

Each core of `L` from `epoch(S) + 2` on is one that an update wrote, and `L` still holds it.

A member that left the candidates at an update has exited by `L`, or is slashed there.

The sums are those of `Run.CoreLedger`, at the effective balances of each update's input.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The sets of a list of updates -/

/-- A validator that one update of a list admits is in the list's admitted set. -/
theorem mem_coreAdmittedSet {pq : .pq ≤ fork} {updates : List (BeaconState preset fork)}
    {u : BeaconState preset fork} (member : u ∈ updates) {v : ValidatorIndex}
    (admitted : v ∈ updateWritten config pq u \ updateRead pq u) :
    v ∈ coreAdmittedSet config pq updates := by
  induction updates with
  | nil => cases member
  | cons head rest ih =>
    unfold coreAdmittedSet
    rcases List.mem_cons.mp member with rfl | inRest
    · exact Finset.mem_union_left _ admitted
    · exact Finset.mem_union_right _ (ih inRest)

/-- A validator that one update of a list displaces is in the list's displaced set. -/
theorem mem_coreDisplacedSet {pq : .pq ≤ fork} {updates : List (BeaconState preset fork)}
    {u : BeaconState preset fork} (member : u ∈ updates) {v : ValidatorIndex}
    (displaced : v ∈ updateDisplaced config pq u) :
    v ∈ coreDisplacedSet config pq updates := by
  induction updates with
  | nil => cases member
  | cons head rest ih =>
    unfold coreDisplacedSet
    rcases List.mem_cons.mp member with rfl | inRest
    · exact Finset.mem_union_left _ displaced
    · exact Finset.mem_union_right _ (ih inRest)

/-- A validator that one update of a list pops is in the list's popped set. -/
theorem mem_corePoppedSet {pq : .pq ≤ fork} {updates : List (BeaconState preset fork)}
    {u : BeaconState preset fork} (member : u ∈ updates) {v : ValidatorIndex}
    (popped : v ∈ updatePopped config pq u) : v ∈ corePoppedSet config pq updates := by
  induction updates with
  | nil => cases member
  | cons head rest ih =>
    unfold corePoppedSet
    rcases List.mem_cons.mp member with rfl | inRest
    · exact Finset.mem_union_left _ popped
    · exact Finset.mem_union_right _ (ih inRest)

/-- The members that left the candidates at one of a list of updates, from the cores they read. -/
private def coreCreditSet (pq : .pq ≤ fork) :
    List (BeaconState preset fork) → Finset ValidatorIndex
  | [] => ∅
  | u :: rest => (updateRead pq u).filter (leftCandidates u (getCurrentEpoch u + 2) · = true) ∪
      coreCreditSet pq rest

private theorem mem_coreCreditSet {pq : .pq ≤ fork} {updates : List (BeaconState preset fork)}
    {u : BeaconState preset fork} (member : u ∈ updates) {v : ValidatorIndex}
    (read : v ∈ updateRead pq u) (left : leftCandidates u (getCurrentEpoch u + 2) v = true) :
    v ∈ coreCreditSet pq updates := by
  induction updates with
  | nil => cases member
  | cons head rest ih =>
    unfold coreCreditSet
    rcases List.mem_cons.mp member with rfl | inRest
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨read, left⟩)
    · exact Finset.mem_union_right _ (ih inRest)

private theorem coreCreditSet_mem {pq : .pq ≤ fork} {v : ValidatorIndex} :
    ∀ {updates : List (BeaconState preset fork)}, v ∈ coreCreditSet pq updates →
      ∃ u ∈ updates, v ∈ updateRead pq u ∧ leftCandidates u (getCurrentEpoch u + 2) v = true
  | [], member => by simp [coreCreditSet] at member
  | u :: rest, member => by
    unfold coreCreditSet at member
    rcases Finset.mem_union.mp member with here | later
    · obtain ⟨read, left⟩ := Finset.mem_filter.mp here
      exact ⟨u, List.mem_cons_self, read, left⟩
    · obtain ⟨w, inRest, read, left⟩ := coreCreditSet_mem later
      exact ⟨w, List.mem_cons_of_mem _ inRest, read, left⟩

/-- A validator of a list's admitted set is one that an update of the list admits. -/
theorem coreAdmittedSet_mem {pq : .pq ≤ fork} {updates : List (BeaconState preset fork)}
    {v : ValidatorIndex} (member : v ∈ coreAdmittedSet config pq updates) :
    ∃ u ∈ updates, v ∈ updateWritten config pq u \ updateRead pq u := by
  induction updates with
  | nil => simp [coreAdmittedSet] at member
  | cons head rest ih =>
    unfold coreAdmittedSet at member
    rcases Finset.mem_union.mp member with here | later
    · exact ⟨head, List.mem_cons_self, here⟩
    · obtain ⟨u, inRest, admitted⟩ := ih later
      exact ⟨u, List.mem_cons_of_mem _ inRest, admitted⟩

/-! ## Reads at an update input and at the state its slot starts from -/

/-- A core that a state holds is its held core. -/
theorem coreSetAt_eq_heldCore (pq : .pq ≤ fork) (state : BeaconState preset fork)
    (epoch : Epoch) : coreSetAt state pq epoch = heldCore pq state epoch :=
  rfl

/-- A validator that left the candidates is inactive at the epoch, or slashed. -/
theorem leftCandidates_cases {state : BeaconState preset fork} {epoch : Epoch}
    {v : ValidatorIndex} (left : leftCandidates state epoch v = true) :
    isActiveAt state epoch v.toNat = false ∨ (slashedFlagAt state v.toNat).getD false = true := by
  unfold leftCandidates at left
  unfold isActiveAt slashedFlagAt
  cases found : state.validators.data[v.toNat]? with
  | none => simp
  | some w =>
    rw [found] at left
    simp only [Option.map_some, Option.getD_some]
    cases h : isActiveValidator w epoch <;> simp_all

/-- An update input reads what the state its slot starts from reads.

It has the same epoch, attesting sets and slashed flags.

It has the same activity up to the fixed epoch of that state.

The run goes on from that state to its end. -/
theorem Run.UpdateAt.facts {first last : ForkedBeaconState preset}
    {run : Run config checks first last} {m u : BeaconState preset fork} (pq : .pq ≤ fork)
    (input : Run.UpdateAt run m u) :
    getCurrentEpoch u = getCurrentEpoch m ∧
    (∀ e, getAttestingSet u pq e = getAttestingSet m pq e) ∧
    (∀ e ≤ activityFixedEpoch m, ∀ p, isActiveAt u e p = isActiveAt m e p) ∧
    (∀ p, (slashedFlagAt u p).getD false = (slashedFlagAt m p).getD false) ∧
    Nonempty (Run config checks ⟨fork, m⟩ last) := by
  obtain ⟨slotRun, next, computed, contains, -, -, head, -⟩ := input
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cachedSlot : slotRun.cached.slot = m.slot := by rw [cachedEq]
  have cachedValidators : slotRun.cached.validators = m.validators := by rw [cachedEq]
  have cached : SetsKept m slotRun.cached := by rw [cachedEq]; exact .of_eq
  have headSets : SetsKept slotRun.cached u :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have slot := (stepKeeps_epochTrace altair head).2.1
  have epochEq : getCurrentEpoch u = getCurrentEpoch m := by
    simp only [getCurrentEpoch, slot, cachedSlot]
  have fixedEq : activityFixedEpoch slotRun.cached = activityFixedEpoch m := by
    simp only [activityFixedEpoch, getCurrentEpoch, cachedSlot]
  obtain ⟨-, post, -⟩ := Run.contains_split run (Step.slot computed) contains
  refine ⟨epochEq, fun e => by rw [headSets.getAttestingSet_eq, cached.getAttestingSet_eq],
    fun e low p => ?_, fun p => ?_, ⟨(Run.nil.snoc (Step.slot computed)).append post⟩⟩
  · rw [activeKept_epochTrace altair head e (fixedEq ▸ low) p]
    simp only [isActiveAt, cachedValidators]
  · rw [head.slashedFlagAt_eq p]
    simp only [slashedFlagAt, cachedValidators]

/-- A run from a split state passes a state in the epoch before its end's, or starts there. -/
private theorem Run.exists_mid (pq : .pq ≤ fork) {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩) :
    ∃ (mid : BeaconState preset fork) (_ : Run config checks ⟨fork, split⟩ ⟨fork, mid⟩),
      Nonempty (Run config checks ⟨fork, mid⟩ ⟨fork, last⟩) ∧
      (getCurrentEpoch mid).toNat =
        max (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) := by
  have low : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch last).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  by_cases same : (getCurrentEpoch last).toNat = (getCurrentEpoch split).toNat
  · exact ⟨split, .nil, ⟨run⟩, by rw [Nat.max_def]; split <;> omega⟩
  · obtain ⟨⟨f, mid⟩, toMid, toLast, epoch, -⟩ :=
      Run.exists_epoch_split run ((getCurrentEpoch last).toNat - 1) (by dsimp only; omega)
        (by dsimp only; omega)
    have forkEq : fork = f := (Run.fork_eq_of_pq toMid pq).symm
    subst forkEq
    exact ⟨mid, toMid, ⟨toLast⟩, by dsimp only at epoch; rw [Nat.max_def]; split <;> omega⟩

/-- An epoch one past a state's is the state's epoch plus one. -/
theorem eq_epoch_succ (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (state : BeaconState preset fork) {t : Epoch}
    (same : t.toNat = (getCurrentEpoch state).toNat + 1) : t = getCurrentEpoch state + 1 := by
  apply UInt64.toNat_inj.mp
  have below := getCurrentEpoch_succ_lt_farFuture twoSlots state
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## The ledger of a branch -/

/-- **The core ledger of a branch of the PQ pin, from a run from genesis.**

A run from PQ goes from a split state `S` that a run from genesis reaches to a last state `L`.

`L` is at most three epochs after `S`.

Then the run's updates up to the epoch before `L`'s form a `PinBranchLedger`.

Its budget is the split's `core_entry_balance`, and one `coreEntryChurnCap` for each update. -/
theorem Run.pinBranchLedger_of_genesis (caps : CapOrder preset)
    -- From Izar the run's balances are within Izar's maximum only if that is at least Electra's.
    (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} (pre : Run config checks g ⟨fork, split⟩)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (shallow : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch split).toNat + 3) :
    ∃ updates, PinBranchUpdates config checks pq split last updates ∧
      PinBranchLedger config pq split last updates
        ((split.coreEntryBalance pq).toNat +
          updates.length * coreEntryChurnCap config preset) := by
  obtain ⟨mid, toMid, ⟨toLast⟩, midEpoch⟩ := Run.exists_mid pq run
  obtain ⟨updates, ledger, -, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised pre toMid
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  set c := (getCurrentEpoch split).toNat with hc
  set L := (getCurrentEpoch last).toNat with hL
  set K := coreSetAt split pq (getCurrentEpoch split + 1) with hK
  have lengthEq := ledger.length
  have midLo := le_max_left c (L - 1)
  have midHi := le_max_right c (L - 1)
  have midCases := max_choice c (L - 1)
  have lastBound : L < 2 ^ 64 := UInt64.toNat_lt _
  have seed := window.seedRoom
  rw [window.lookahead, UInt64.toNat_one] at seed
  -- With an update, the last state is at least two epochs after the split.
  have spread : ∀ i, i < updates.length → c + i + 2 ≤ L := fun i h => by omega
  -- The facts of each update, read at the state its slot starts from.
  have facts : ∀ i (h : i < updates.length), ∃ m : BeaconState preset fork,
      (getCurrentEpoch m).toNat = c + i ∧
      Nonempty (Run config checks g ⟨fork, m⟩) ∧
      Nonempty (Run config checks ⟨fork, m⟩ ⟨fork, last⟩) ∧
      (∀ e, getAttestingSet updates[i] pq e = getAttestingSet m pq e) ∧
      (∀ e ≤ activityFixedEpoch m, ∀ p, isActiveAt updates[i] e p = isActiveAt m e p) ∧
      (∀ p, (slashedFlagAt updates[i] p).getD false = (slashedFlagAt m p).getD false) := by
    intro i h
    obtain ⟨m, input, epochM, ⟨toM⟩⟩ := ledger.onRun i h
    obtain ⟨-, sets, active, slashed, ⟨toEnd⟩⟩ := input.facts pq
    refine ⟨m, ?_, ⟨pre.append toM⟩, ⟨toEnd.append toLast⟩, sets, active, slashed⟩
    rw [epochM]
    exact ledger.epochAt i h
  -- The first update reads the split's next core, and each later one the core written before it.
  have readZero : ∀ h : 0 < updates.length, updateRead pq updates[0] = K := by
    intro h
    rw [ledger.readAt 0 h]
    rfl
  have readSucc : ∀ j (h : j + 1 < updates.length),
      updateRead pq updates[j + 1] = updateWritten config pq updates[j] := by
    intro j h
    rw [ledger.readAt (j + 1) h]
    simp [chainRead, List.getElem?_eq_getElem (Nat.lt_of_succ_lt h)]
  -- The last state reads each written core at its epoch.
  have written : ∀ j (h : j < updates.length) (t : Epoch), t.toNat = c + j + 2 →
      coreSetAt last pq t = updateWritten config pq updates[j] := by
    intro j h t same
    by_cases inner : j + 1 < updates.length
    · obtain ⟨m, epochM, -, ⟨toLastM⟩, sets, -, -⟩ := facts (j + 1) inner
      have epochU := ledger.epochAt (j + 1) inner
      rw [← readSucc j inner, coreSetAt_kept window pq toLastM (hi := L)
        (fun E lo hi => by omega) le_rfl, coreSetAt_eq_heldCore,
        eq_epoch_succ twoSlots m (t := t) (by omega)]
      have epochEq : getCurrentEpoch updates[j + 1] = getCurrentEpoch m :=
        UInt64.toNat_inj.mp (by omega)
      unfold updateRead heldCore
      rw [epochEq, sets]
    · have lastIndex : j + 1 = updates.length := by omega
      have chain : chainRead config pq split updates updates.length =
          updateWritten config pq updates[j] := by
        rw [← lastIndex]
        simp [chainRead, List.getElem?_eq_getElem h]
      rw [← chain, ← ledger.lastNext, coreSetAt_kept window pq toLast (hi := L)
        (fun E lo hi => by omega) le_rfl, coreSetAt_eq_heldCore,
        eq_epoch_succ twoSlots mid (t := t) (by omega)]
  -- A member of a written core is in the split's next core, or an update admitted it.
  have cover : ∀ j (h : j < updates.length), ∀ v ∈ updateWritten config pq updates[j],
      v ∈ K ∨ v ∈ coreAdmittedSet config pq updates := by
    intro j
    induction j with
    | zero =>
      intro h v member
      by_cases r : v ∈ updateRead pq updates[0]
      · rw [readZero h] at r
        exact .inl r
      · exact .inr (mem_coreAdmittedSet (List.getElem_mem h) (Finset.mem_sdiff.mpr ⟨member, r⟩))
    | succ j ih =>
      intro h v member
      by_cases r : v ∈ updateRead pq updates[j + 1]
      · rw [readSucc j h] at r
        exact ih (by omega) v r
      · exact .inr (mem_coreAdmittedSet (List.getElem_mem h) (Finset.mem_sdiff.mpr ⟨member, r⟩))
  -- The members that left the candidates, split by their slashed flag at the last state.
  set credits := coreCreditSet pq updates
  set departed := credits.filter fun v => (slashedFlagAt last v.toNat).getD false = false
  set slashedOut := credits.filter fun v => (slashedFlagAt last v.toNat).getD false = true
  have classify : ∀ u ∈ updates, ∀ v ∈ updateRead pq u,
      leftCandidates u (getCurrentEpoch u + 2) v = true → v ∈ departed ∨ v ∈ slashedOut := by
    intro u member v read left
    have inCredits := mem_coreCreditSet member read left
    cases flag : (slashedFlagAt last v.toNat).getD false
    · exact .inl (Finset.mem_filter.mpr ⟨inCredits, flag⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨inCredits, flag⟩)
  -- A read member that the written core lacks was displaced, or left the candidates.
  have removed : ∀ j (h : j < updates.length), ∀ v ∈ updateRead pq updates[j],
      v ∉ updateWritten config pq updates[j] →
        v ∈ coreDisplacedSet config pq updates ∨ v ∈ departed ∨ v ∈ slashedOut := by
    intro j h v read gone
    cases left : leftCandidates updates[j] (getCurrentEpoch updates[j] + 2) v
    · exact .inl (mem_coreDisplacedSet (List.getElem_mem h)
        (Finset.mem_filter.mpr ⟨read, gone, left⟩))
    · exact .inr (classify _ (List.getElem_mem h) v read left)
  -- A member of the split's next core that a written core lacks was dropped by an update by then.
  have fromK : ∀ gone : ValidatorIndex → Prop,
      (∀ j (h : j < updates.length), ∀ v ∈ updateRead pq updates[j],
        v ∉ updateWritten config pq updates[j] → gone v) →
      ∀ j (h : j < updates.length), ∀ v ∈ K, v ∉ updateWritten config pq updates[j] → gone v := by
    intro _ removed j
    induction j with
    | zero =>
      intro h v k gone
      exact removed 0 h v (by rw [readZero h]; exact k) gone
    | succ j ih =>
      intro h v k gone
      by_cases prev : v ∈ updateWritten config pq updates[j]
      · exact removed (j + 1) h v (by rw [readSucc j h]; exact prev) gone
      · exact ih (by omega) v k prev
  -- A member of a core that an update reads is in a core of the split or of the last state.
  have held : ∀ i (h : i < updates.length), ∀ v ∈ updateRead pq updates[i],
      v ∈ heldCoreSets split pq ∪ heldCoreSets last pq := by
    intro i h v read
    cases i with
    | zero =>
      rw [readZero h] at read
      exact Finset.mem_union_left _ (Finset.mem_union_right _ read)
    | succ j =>
      rw [readSucc j h, ← written j (by omega) (getPreviousEpoch last)
        (by rw [getPreviousEpoch_toNat]; omega)] at read
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ read))
  -- A read member that is inactive two epochs after the update's exited between, by `L`.
  have exits : ∀ i (h : i < updates.length), ∀ v ∈ updateRead pq updates[i],
      isActiveAt updates[i] (getCurrentEpoch updates[i] + 2) v.toNat = false →
        PinExited pq split last v := by
    intro i h v read inactiveU
    refine ⟨held i h v read, ?_⟩
    obtain ⟨m, epochM, ⟨toM⟩, ⟨toLastM⟩, sets, active, -⟩ := facts i h
    have epochU := ledger.epochAt i h
    have bound := spread i h
    unfold updateRead heldCore at read
    rw [sets] at read
    -- The epochs one and two after the update's.
    set e1 := getCurrentEpoch updates[i] + 1 with he1
    set e2 := getCurrentEpoch updates[i] + 2 with he2
    have e1Nat : e1.toNat = c + i + 1 := by
      rw [he1, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega
    have e2Nat : e2.toNat = c + i + 2 := by
      rw [he2, UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have fixedNat := activityFixedEpoch_toNat m
    have e1Fixed : e1 ≤ activityFixedEpoch m := UInt64.le_iff_toNat_le.mpr (by
      rw [fixedNat]
      exact Nat.le_min.mpr ⟨by omega, by omega⟩)
    have e2Fixed : e2 ≤ activityFixedEpoch m := UInt64.le_iff_toNat_le.mpr (by
      rw [fixedNat]
      exact Nat.le_min.mpr ⟨by omega, by omega⟩)
    -- The member is in the core of `e1` at `m`, so it is active there at `m`.
    have wellFormed := toM.attestingSetsWellFormed window.seedRoom
      (AttestingSetsWellFormed.of_lt early g.state)
    have activeM : isActiveAt m e1 v.toNat = true := by
      cases readOk : getAttestingSet m pq e1 with
      | error _ =>
        rw [readOk] at read
        simp at read
      | ok set =>
        rw [readOk] at read
        have inMembers : v ∈ set.members := by
          simp only [AttestingSet.members_eq_mergeSort]
          exact (List.mergeSort_perm _ _).mem_iff.mpr
            (List.mem_append_left _ (List.mem_toFinset.mp read))
        have inside := wellFormed.inRange pq e1 set readOk v inMembers
        have found := Array.getElem?_eq_getElem inside
        exact isActiveAt_eq_true_iff.mpr ⟨_, found,
          wellFormed.active pq e1 set readOk v inMembers _ found⟩
    have kept := activeKept_of_chainSteps_of_pq toLastM.chainSteps (Nat.le_trans (by decide) pq)
    have activeL : isActiveAt last e1 v.toNat = true := by
      rw [kept e1 e1Fixed]
      exact activeM
    obtain ⟨w, foundL, activeW⟩ := isActiveAt_eq_true_iff.mp activeL
    have inactiveL : isActiveAt last e2 v.toNat = false := by
      rw [kept e2 e2Fixed, ← active e2 e2Fixed]
      exact inactiveU
    simp only [isActiveAt, foundL, Option.map_some, Option.getD_some] at inactiveL
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeW
    simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at inactiveL
    obtain ⟨activated, current⟩ := activeW
    have activatedNat := UInt64.le_iff_toNat_le.mp activated
    have currentNat := UInt64.lt_iff_toNat_lt.mp current
    have exitLe : w.exitEpoch.toNat ≤ e2.toNat := by
      rcases inactiveL with notActivated | notBefore
      · exact absurd (UInt64.le_iff_toNat_le.mpr (by omega)) notActivated
      · exact Nat.le_of_not_lt fun lt => notBefore (UInt64.lt_iff_toNat_lt.mpr lt)
    exact ⟨w, foundL, by omega, by omega⟩
  -- A member that left the candidates unslashed exited after the split's next epoch, by `L`.
  have departs : ∀ v ∈ departed, PinDeparted pq split last v := by
    intro v member
    obtain ⟨inCredits, unslashed⟩ := Finset.mem_filter.mp member
    obtain ⟨u, inUpdates, read, left⟩ := coreCreditSet_mem inCredits
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp inUpdates
    -- It left the candidates unslashed, so it was inactive two epochs after the update's.
    have inactive : isActiveAt updates[i] (getCurrentEpoch updates[i] + 2) v.toNat = false := by
      rcases leftCandidates_cases left with inactive | flagged
      · exact inactive
      · exfalso
        obtain ⟨m, -, -, ⟨toLastM⟩, -, -, slashed⟩ := facts i h
        rw [slashed] at flagged
        obtain ⟨w0, foundM, flagM⟩ : ∃ w0, m.validators.data[v.toNat]? = some w0 ∧
            w0.slashed = true := by
          cases foundM : m.validators.data[v.toNat]? with
          | none => simp [slashedFlagAt, foundM] at flagged
          | some w0 => exact ⟨w0, rfl, by simpa [slashedFlagAt, foundM] using flagged⟩
        obtain ⟨w1, foundL, flagL⟩ := toLastM.slashedPersistence v.toNat w0 foundM flagM
        have foundL' : last.validators.data[v.toNat]? = some w1 := foundL
        simp [slashedFlagAt, foundL', flagL] at unslashed
    obtain ⟨inHeld, w, found, low, high⟩ := exits i h v read inactive
    exact ⟨inHeld, w, found, by simpa [slashedFlagAt, found] using unslashed, low, high⟩
  -- A read member that the written core lacks was popped while active, or exited.
  have dropped : ∀ j (h : j < updates.length), ∀ v ∈ updateRead pq updates[j],
      v ∉ updateWritten config pq updates[j] →
        v ∈ corePoppedSet config pq updates ∨ PinExited pq split last v := by
    intro j h v read gone
    cases active : isActiveAt updates[j] (getCurrentEpoch updates[j] + 2) v.toNat
    · exact .inr (exits j h v read active)
    · refine .inl (mem_corePoppedSet (List.getElem_mem h) ?_)
      unfold updatePopped
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨read, gone⟩,
        isActiveAt_eq_true_iff.mp active⟩
  -- A slashed member that left is in a core of the split or of the last state, slashed there.
  have slashes : ∀ v ∈ slashedOut, v ∈ heldCoreSets split pq ∪ heldCoreSets last pq ∧
      (slashedFlagAt last v.toNat).getD false = true := by
    intro v member
    obtain ⟨inCredits, flag⟩ := Finset.mem_filter.mp member
    obtain ⟨u, inUpdates, read, -⟩ := coreCreditSet_mem inCredits
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp inUpdates
    exact ⟨held i h v read, flag⟩
  -- The index of a core of the last state, from the split's epoch plus two.
  have index : ∀ t : Epoch, c + 2 ≤ t.toNat → t.toNat ≤ L → t.toNat - c - 2 < updates.length :=
    fun t lo hi => by omega
  refine ⟨updates, ⟨mid, toMid, _, ledger, ⟨toLast⟩, midEpoch⟩, departed, slashedOut,
    ?_, ?_, ?_, ⟨classify, departs, slashes⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro t lo hi v member
    rw [written (t.toNat - c - 2) (index t lo hi) t (by omega)] at member
    exact cover _ _ v member
  · intro t lo hi _ v k gone
    rw [written (t.toNat - c - 2) (index t lo hi) t (by omega)] at gone
    exact fromK _ removed _ _ v k gone
  · intro t lo hi _ v member gone
    rw [written (t.toNat - c - 3 + 1) (by omega) t (by omega)] at gone
    have prior : (t - 1).toNat = c + (t.toNat - c - 3) + 2 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_one]; omega)), UInt64.toNat_one]
      omega
    rw [written (t.toNat - c - 3) (by omega) (t - 1) prior] at member
    exact removed _ (by omega) v (by rw [readSucc _ (by omega)]; exact member) gone
  · have limits := ledger.limits
    have within := ledger.admitted_limits
    simp only [coreDepartedSum]
    omega
  · have limits := ledger.limits
    have within := ledger.displaced_limits
    simp only [coreDepartedSum]
    omega
  · intro t lo hi v k gone
    rw [written (t.toNat - c - 2) (index t lo hi) t (by omega)] at gone
    exact fromK _ dropped _ _ v k gone
  · intro t lo hi v member gone
    rw [written (t.toNat - c - 3 + 1) (by omega) t (by omega)] at gone
    have prior : (t - 1).toNat = c + (t.toNat - c - 3) + 2 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_one]; omega)), UInt64.toNat_one]
      omega
    rw [written (t.toNat - c - 3) (by omega) (t - 1) prior] at member
    exact dropped _ (by omega) v (by rw [readSucc _ (by omega)]; exact member) gone
  · -- The bank at the split and the limits, each within the churn cap, pay for the seats.
    have limits := ledger.limits
    have popped := ledger.popped
    omega

/-- **The core ledger of a branch of the PQ pin at every depth, from a run from genesis.**

A run from PQ goes from a split state `S` that a run from genesis reaches to a last state `L`.

`L` is at most `depth` epochs after `S`.

Then the run's updates up to the epoch before `L`'s form a `PinRunBranchLedger`.

Each credit is in the core that its update reads, which the run's state at that update holds.

Its budget is three times `MAX_EFFECTIVE_BALANCE_IZAR`, and `depth` times `coreEntryChurnCap`. -/
theorem Run.pinRunBranchLedger_of_genesis (caps : CapOrder preset)
    -- From Izar the run's balances are within Izar's maximum only if that is at least Electra's.
    (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} (pre : Run config checks g ⟨fork, split⟩)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩) {depth : ℕ}
    (deep : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch split).toNat + depth) :
    ∃ updates, PinBranchUpdates config checks pq split last updates ∧
      PinRunBranchLedger config checks pq split last updates
        (3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          depth * coreEntryChurnCap config preset) := by
  obtain ⟨mid, toMid, ⟨toLast⟩, midEpoch⟩ := Run.exists_mid pq run
  obtain ⟨updates, ledger, admLe, dispLe⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised pre toMid
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  set c := (getCurrentEpoch split).toNat with hc
  set L := (getCurrentEpoch last).toNat with hL
  set K := coreSetAt split pq (getCurrentEpoch split + 1) with hK
  have lengthEq := ledger.length
  have midLo := le_max_left c (L - 1)
  have midHi := le_max_right c (L - 1)
  have midCases := max_choice c (L - 1)
  have lastBound : L < 2 ^ 64 := UInt64.toNat_lt _
  have seed := window.seedRoom
  rw [window.lookahead, UInt64.toNat_one] at seed
  -- With an update, the last state is at least two epochs after the split.
  have spread : ∀ i, i < updates.length → c + i + 2 ≤ L := fun i h => by omega
  -- The facts of each update, read at the state its slot starts from.
  have facts : ∀ i (h : i < updates.length), ∃ m : BeaconState preset fork,
      (getCurrentEpoch m).toNat = c + i ∧
      Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, m⟩) ∧
      Nonempty (Run config checks g ⟨fork, m⟩) ∧
      Nonempty (Run config checks ⟨fork, m⟩ ⟨fork, last⟩) ∧
      (∀ e, getAttestingSet updates[i] pq e = getAttestingSet m pq e) ∧
      (∀ e ≤ activityFixedEpoch m, ∀ p, isActiveAt updates[i] e p = isActiveAt m e p) ∧
      (∀ p, (slashedFlagAt updates[i] p).getD false = (slashedFlagAt m p).getD false) := by
    intro i h
    obtain ⟨m, input, epochM, ⟨toM⟩⟩ := ledger.onRun i h
    obtain ⟨-, sets, active, slashed, ⟨toEnd⟩⟩ := input.facts pq
    refine ⟨m, ?_, ⟨toM⟩, ⟨pre.append toM⟩, ⟨toEnd.append toLast⟩, sets, active, slashed⟩
    rw [epochM]
    exact ledger.epochAt i h
  -- The first update reads the split's next core, and each later one the core written before it.
  have readZero : ∀ h : 0 < updates.length, updateRead pq updates[0] = K := by
    intro h
    rw [ledger.readAt 0 h]
    rfl
  have readSucc : ∀ j (h : j + 1 < updates.length),
      updateRead pq updates[j + 1] = updateWritten config pq updates[j] := by
    intro j h
    rw [ledger.readAt (j + 1) h]
    simp [chainRead, List.getElem?_eq_getElem (Nat.lt_of_succ_lt h)]
  -- The last state holds the cores of its window, and no other.
  have ring : RingHolds last L :=
    (pre.append run).ringHolds window.lookahead window.three
      (RingHolds.of_lt early g.state (getCurrentEpoch g.state).toNat)
  have outside : ∀ t : Epoch, t.toNat + 1 < L → coreSetAt last pq t = ∅ := by
    intro t low
    unfold coreSetAt
    cases read : getAttestingSet last pq t with
    | error _ => rfl
    | ok set =>
      have inside := (ring pq t).mp ⟨set, read⟩
      unfold inWindow at inside
      omega
  have heldIn : ∀ t : Epoch, (∃ set, getAttestingSet last pq t = .ok set) → L ≤ t.toNat + 1 :=
    fun t hold => ((ring pq t).mp hold).1
  -- The last state reads each written core of its window at its epoch.
  have written : ∀ j (h : j < updates.length) (t : Epoch), t.toNat = c + j + 2 →
      L ≤ c + j + 3 → coreSetAt last pq t = updateWritten config pq updates[j] := by
    intro j h t same recent
    by_cases inner : j + 1 < updates.length
    · obtain ⟨m, epochM, -, -, ⟨toLastM⟩, sets, -, -⟩ := facts (j + 1) inner
      have epochU := ledger.epochAt (j + 1) inner
      rw [← readSucc j inner, coreSetAt_kept window pq toLastM (hi := L)
        (fun E lo hi => by omega) le_rfl, coreSetAt_eq_heldCore,
        eq_epoch_succ twoSlots m (t := t) (by omega)]
      have epochEq : getCurrentEpoch updates[j + 1] = getCurrentEpoch m :=
        UInt64.toNat_inj.mp (by omega)
      unfold updateRead heldCore
      rw [epochEq, sets]
    · have lastIndex : j + 1 = updates.length := by omega
      have chain : chainRead config pq split updates updates.length =
          updateWritten config pq updates[j] := by
        rw [← lastIndex]
        simp [chainRead, List.getElem?_eq_getElem h]
      rw [← chain, ← ledger.lastNext, coreSetAt_kept window pq toLast (hi := L)
        (fun E lo hi => by omega) le_rfl, coreSetAt_eq_heldCore,
        eq_epoch_succ twoSlots mid (t := t) (by omega)]
  -- A member of a written core is in the split's next core, or an update admitted it.
  have cover : ∀ j (h : j < updates.length), ∀ v ∈ updateWritten config pq updates[j],
      v ∈ K ∨ v ∈ coreAdmittedSet config pq updates := by
    intro j
    induction j with
    | zero =>
      intro h v member
      by_cases r : v ∈ updateRead pq updates[0]
      · rw [readZero h] at r
        exact .inl r
      · exact .inr (mem_coreAdmittedSet (List.getElem_mem h) (Finset.mem_sdiff.mpr ⟨member, r⟩))
    | succ j ih =>
      intro h v member
      by_cases r : v ∈ updateRead pq updates[j + 1]
      · rw [readSucc j h] at r
        exact ih (by omega) v r
      · exact .inr (mem_coreAdmittedSet (List.getElem_mem h) (Finset.mem_sdiff.mpr ⟨member, r⟩))
  -- The members that left the candidates, split by their slashed flag at the last state.
  set credits := coreCreditSet pq updates
  set departed := credits.filter fun v => (slashedFlagAt last v.toNat).getD false = false
  set slashedOut := credits.filter fun v => (slashedFlagAt last v.toNat).getD false = true
  have classify : ∀ u ∈ updates, ∀ v ∈ updateRead pq u,
      leftCandidates u (getCurrentEpoch u + 2) v = true → v ∈ departed ∨ v ∈ slashedOut := by
    intro u member v read left
    have inCredits := mem_coreCreditSet member read left
    cases flag : (slashedFlagAt last v.toNat).getD false
    · exact .inl (Finset.mem_filter.mpr ⟨inCredits, flag⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨inCredits, flag⟩)
  -- A read member that the written core lacks was displaced, or left the candidates.
  have removed : ∀ j (h : j < updates.length), ∀ v ∈ updateRead pq updates[j],
      v ∉ updateWritten config pq updates[j] →
        v ∈ coreDisplacedSet config pq updates ∨ v ∈ departed ∨ v ∈ slashedOut := by
    intro j h v read gone
    cases left : leftCandidates updates[j] (getCurrentEpoch updates[j] + 2) v
    · exact .inl (mem_coreDisplacedSet (List.getElem_mem h)
        (Finset.mem_filter.mpr ⟨read, gone, left⟩))
    · exact .inr (classify _ (List.getElem_mem h) v read left)
  -- A member of the split's next core that a written core lacks was removed by then.
  have fromK : ∀ j (h : j < updates.length), ∀ v ∈ K, v ∉ updateWritten config pq updates[j] →
      v ∈ coreDisplacedSet config pq updates ∨ v ∈ departed ∨ v ∈ slashedOut := by
    intro j
    induction j with
    | zero =>
      intro h v k gone
      exact removed 0 h v (by rw [readZero h]; exact k) gone
    | succ j ih =>
      intro h v k gone
      by_cases prev : v ∈ updateWritten config pq updates[j]
      · exact removed (j + 1) h v (by rw [readSucc j h]; exact prev) gone
      · exact ih (by omega) v k prev
  -- A member of a core that an update reads is in a core that the run's state there holds.
  have held : ∀ i (h : i < updates.length), ∀ v ∈ updateRead pq updates[i],
      PinRunHeld config checks pq split last v := by
    intro i h v read
    obtain ⟨m, epochM, ⟨toM⟩, -, ⟨toLastM⟩, sets, -, -⟩ := facts i h
    have epochU := ledger.epochAt i h
    have epochEq : getCurrentEpoch updates[i] = getCurrentEpoch m :=
      UInt64.toNat_inj.mp (by omega)
    have readEq : updateRead pq updates[i] = coreSetAt m pq (getCurrentEpoch m + 1) := by
      rw [coreSetAt_eq_heldCore, ← epochEq]
      exact heldCore_congr (sets _)
    rw [readEq] at read
    exact ⟨m, ⟨toM⟩, ⟨toLastM⟩, Finset.mem_union_right _ read⟩
  -- A member that left the candidates unslashed exited after the split's next epoch, by `L`.
  have departs : ∀ v ∈ departed, PinRunDeparted config checks pq split last v := by
    intro v member
    obtain ⟨inCredits, unslashed⟩ := Finset.mem_filter.mp member
    obtain ⟨u, inUpdates, read, left⟩ := coreCreditSet_mem inCredits
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp inUpdates
    refine ⟨held i h v read, ?_⟩
    obtain ⟨m, epochM, -, ⟨toM⟩, ⟨toLastM⟩, sets, active, slashed⟩ := facts i h
    have epochU := ledger.epochAt i h
    have bound := spread i h
    unfold updateRead heldCore at read
    rw [sets] at read
    -- The epochs one and two after the update's.
    set e1 := getCurrentEpoch updates[i] + 1 with he1
    set e2 := getCurrentEpoch updates[i] + 2 with he2
    have e1Nat : e1.toNat = c + i + 1 := by
      rw [he1, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega
    have e2Nat : e2.toNat = c + i + 2 := by
      rw [he2, UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have fixedNat := activityFixedEpoch_toNat m
    have e1Fixed : e1 ≤ activityFixedEpoch m := UInt64.le_iff_toNat_le.mpr (by
      rw [fixedNat]
      exact Nat.le_min.mpr ⟨by omega, by omega⟩)
    have e2Fixed : e2 ≤ activityFixedEpoch m := UInt64.le_iff_toNat_le.mpr (by
      rw [fixedNat]
      exact Nat.le_min.mpr ⟨by omega, by omega⟩)
    -- The member is in the core of `e1` at `m`, so it is active there at `m`.
    have wellFormed := toM.attestingSetsWellFormed window.seedRoom
      (AttestingSetsWellFormed.of_lt early g.state)
    have activeM : isActiveAt m e1 v.toNat = true := by
      cases readOk : getAttestingSet m pq e1 with
      | error _ =>
        rw [readOk] at read
        simp at read
      | ok set =>
        rw [readOk] at read
        have inMembers : v ∈ set.members := by
          simp only [AttestingSet.members_eq_mergeSort]
          exact (List.mergeSort_perm _ _).mem_iff.mpr
            (List.mem_append_left _ (List.mem_toFinset.mp read))
        have inside := wellFormed.inRange pq e1 set readOk v inMembers
        have found := Array.getElem?_eq_getElem inside
        exact isActiveAt_eq_true_iff.mpr ⟨_, found,
          wellFormed.active pq e1 set readOk v inMembers _ found⟩
    have kept := activeKept_of_chainSteps_of_pq toLastM.chainSteps (Nat.le_trans (by decide) pq)
    have activeL : isActiveAt last e1 v.toNat = true := by
      rw [kept e1 e1Fixed]
      exact activeM
    obtain ⟨w, foundL, activeW⟩ := isActiveAt_eq_true_iff.mp activeL
    have notSlashed : w.slashed = false := by
      simpa [slashedFlagAt, foundL] using unslashed
    -- It left the candidates unslashed, so it was inactive at `e2`.
    have inactiveU : isActiveAt updates[i] e2 v.toNat = false := by
      rcases leftCandidates_cases left with inactive | flagged
      · exact inactive
      · exfalso
        rw [slashed] at flagged
        obtain ⟨w0, foundM, flagM⟩ : ∃ w0, m.validators.data[v.toNat]? = some w0 ∧
            w0.slashed = true := by
          cases foundM : m.validators.data[v.toNat]? with
          | none => simp [slashedFlagAt, foundM] at flagged
          | some w0 => exact ⟨w0, rfl, by simpa [slashedFlagAt, foundM] using flagged⟩
        obtain ⟨w1, foundL', flagL⟩ := toLastM.slashedPersistence v.toNat w0 foundM flagM
        rw [foundL] at foundL'
        cases foundL'
        rw [notSlashed] at flagL
        cases flagL
    have inactiveL : isActiveAt last e2 v.toNat = false := by
      rw [kept e2 e2Fixed, ← active e2 e2Fixed]
      exact inactiveU
    simp only [isActiveAt, foundL, Option.map_some, Option.getD_some] at inactiveL
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeW
    simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at inactiveL
    obtain ⟨activated, current⟩ := activeW
    have activatedNat := UInt64.le_iff_toNat_le.mp activated
    have currentNat := UInt64.lt_iff_toNat_lt.mp current
    have exitLe : w.exitEpoch.toNat ≤ e2.toNat := by
      rcases inactiveL with notActivated | notBefore
      · exact absurd (UInt64.le_iff_toNat_le.mpr (by omega)) notActivated
      · exact Nat.le_of_not_lt fun lt => notBefore (UInt64.lt_iff_toNat_lt.mpr lt)
    exact ⟨w, foundL, notSlashed, by omega, by omega⟩
  -- A slashed member that left is in a core that the run holds, and slashed at the last state.
  have slashes : ∀ v ∈ slashedOut, PinRunHeld config checks pq split last v ∧
      (slashedFlagAt last v.toNat).getD false = true := by
    intro v member
    obtain ⟨inCredits, flag⟩ := Finset.mem_filter.mp member
    obtain ⟨u, inUpdates, read, -⟩ := coreCreditSet_mem inCredits
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp inUpdates
    exact ⟨held i h v read, flag⟩
  -- The index of a core of the last state, from the split's epoch plus two.
  have index : ∀ t : Epoch, c + 2 ≤ t.toNat → t.toNat ≤ L → t.toNat - c - 2 < updates.length :=
    fun t lo hi => by omega
  have lengthLe : updates.length ≤ depth := by omega
  refine ⟨updates, ⟨mid, toMid, _, ledger, ⟨toLast⟩, midEpoch⟩, departed, slashedOut,
    ?_, ?_, ?_, ⟨classify, departs, slashes⟩, ?_, ?_⟩
  · intro t lo hi v member
    by_cases old : t.toNat + 1 < L
    · rw [outside t old] at member
      exact absurd member (Finset.notMem_empty v)
    rw [written (t.toNat - c - 2) (index t lo hi) t (by omega) (by omega)] at member
    exact cover _ _ v member
  · intro t lo hi hold v k gone
    have recent := heldIn t hold
    rw [written (t.toNat - c - 2) (index t lo hi) t (by omega) (by omega)] at gone
    exact fromK _ _ v k gone
  · intro t lo hi hold v member gone
    have recent := heldIn t hold
    have prior0 : (t - 1).toNat = t.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_one]; omega)), UInt64.toNat_one]
    by_cases old : (t - 1).toNat + 1 < L
    · rw [outside (t - 1) old] at member
      exact absurd member (Finset.notMem_empty v)
    rw [written (t.toNat - c - 3 + 1) (by omega) t (by omega) (by omega)] at gone
    have prior : (t - 1).toNat = c + (t.toNat - c - 3) + 2 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_one]; omega)), UInt64.toNat_one]
      omega
    rw [written (t.toNat - c - 3) (by omega) (t - 1) prior (by omega)] at member
    exact removed _ (by omega) v (by rw [readSucc _ (by omega)]; exact member) gone
  · have more := Nat.mul_le_mul_right (coreEntryChurnCap config preset) lengthLe
    simp only [coreDepartedSum]
    omega
  · have more := Nat.mul_le_mul_right (coreEntryChurnCap config preset) lengthLe
    simp only [coreDepartedSum]
    omega

/-- **`PinRunLedgerLaw` holds from PQ on every run from genesis, at every depth.**

Each branch from the split takes the updates of `Run.pinRunBranchLedger_of_genesis`.

A branch ends by the epoch after the call's, so before `pinDepth` epochs from the split. -/
theorem pinRunLedgerLaw_of_genesis (caps : CapOrder preset)
    -- From Izar the run's balances are within Izar's maximum only if that is at least Electra's.
    (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) : PinRunLedgerLaw (fork := fork) config checks g := by
  unfold PinRunLedgerLaw
  intro pq fin split pulled last ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ ⟨toLast⟩ near
  have finLe : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have depthEq : pinDepth pulled fin =
      (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := rfl
  exact Run.pinRunBranchLedger_of_genesis caps raised window twoSlots pq genesis
    (toFin.append fromFin) toLast (by omega)

/-- **`PinCoreLedgerLaw` holds from PQ on every run from genesis (leaf L8(i′)).**

Each branch from the split takes the updates of `Run.pinBranchLedger_of_genesis`.

At depth 4 the branch ends at most three epochs after the split. -/
theorem pinCoreLedgerLaw_of_genesis (caps : CapOrder preset)
    -- From Izar the run's balances are within Izar's maximum only if that is at least Electra's.
    (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) : PinCoreLedgerLaw (fork := fork) config checks g := by
  unfold PinCoreLedgerLaw
  intro pq fin split pulled last ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ ⟨toLast⟩ shallow near
  have finLe : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitLe : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toPulled.chainSteps)
  have depthEq : pinDepth pulled fin =
      (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := rfl
  obtain ⟨updates, branch, ledger⟩ := Run.pinBranchLedger_of_genesis caps raised window twoSlots pq
    genesis (toFin.append fromFin) toLast (by omega)
  -- From the finalized state to the split the bank grows by at most one churn an epoch.
  obtain ⟨before, opening, -, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised toFin fromFin
  have carried : (split.coreEntryBalance pq).toNat ≤ (fin.coreEntryBalance pq).toNat +
      ((getCurrentEpoch split).toNat - (getCurrentEpoch fin).toNat) *
        coreEntryChurnCap config preset := by
    have length : before.length =
        (getCurrentEpoch split).toNat - (getCurrentEpoch fin).toNat := by
      have := opening.length
      omega
    have limits := opening.limits
    have popped := opening.popped
    rw [← length]
    omega
  refine ⟨updates, branch, ledger.mono ?_⟩
  rw [pinCoreChurn_eq_coreEntryChurnCap, Nat.add_mul]
  omega

end EthLib.Consensus.Models.Network
