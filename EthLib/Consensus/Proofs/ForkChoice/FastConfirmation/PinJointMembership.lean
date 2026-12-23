module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCoreLedger
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointKeys
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# The memberships of the PQ pin's keys, from the branch runs

The joint coefficients of `PinJointCoefficients.lean` read bits of each key's memberships.

They hold over every admissible membership, decided by enumeration.

This file reads those bits from a branch's updates and its last state.

The first update reads the split's next core, and each later one the core written before it.

The last state holds each written core at its epoch.

A key that left the candidates at an update is in no core that update or a later one writes.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

namespace PinBranchUpdates

/-- The first update of a branch reads the split's next core. -/
theorem read_zero {pq : .pq ≤ fork} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates)
    (h : 0 < updates.length) :
    updateRead pq updates[0] = coreSetAt split pq (getCurrentEpoch split + 1) := by
  obtain ⟨_, _, _, ledger, _, _⟩ := branch
  rw [ledger.readAt 0 h]
  rfl

/-- Each later update of a branch reads the core that the update before it wrote. -/
theorem read_succ {pq : .pq ≤ fork} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates)
    (j : ℕ) (h : j + 1 < updates.length) :
    updateRead pq updates[j + 1] = updateWritten config pq updates[j] := by
  obtain ⟨_, _, _, ledger, _, _⟩ := branch
  rw [ledger.readAt (j + 1) h]
  simp [chainRead, List.getElem?_eq_getElem (Nat.lt_of_succ_lt h)]

/-- A branch has one update for each epoch from the split's to the epoch before its last state's.
-/
theorem length_eq {pq : .pq ≤ fork} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates) :
    (getCurrentEpoch split).toNat + updates.length =
      max (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) := by
  obtain ⟨_, _, _, ledger, _, epoch⟩ := branch
  rw [← epoch]
  exact ledger.length

/-- The `i`-th update of a branch runs at the split's epoch plus `i`. -/
theorem epoch_eq {pq : .pq ≤ fork} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates)
    (i : ℕ) (h : i < updates.length) :
    (getCurrentEpoch updates[i]).toNat = (getCurrentEpoch split).toNat + i := by
  obtain ⟨_, _, _, ledger, _, _⟩ := branch
  exact ledger.epochAt i h

/-- The facts of a branch's `i`-th update, read at the run's state `m` that its slot starts from.

It has `m`'s epoch, attesting sets and slashed flags, and `m`'s activity up to its fixed epoch.

The branch passes `m`, and goes on from it to its last state. -/
theorem update_facts {pq : .pq ≤ fork} {g : ForkedBeaconState preset}
    {split last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
    (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (i : ℕ) (h : i < updates.length) :
    ∃ m : BeaconState preset fork,
      (getCurrentEpoch m).toNat = (getCurrentEpoch split).toNat + i ∧
      Nonempty (Run config checks g ⟨fork, m⟩) ∧
      Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, m⟩) ∧
      Nonempty (Run config checks ⟨fork, m⟩ ⟨fork, last⟩) ∧
      (∀ e, getAttestingSet updates[i] pq e = getAttestingSet m pq e) ∧
      (∀ e ≤ activityFixedEpoch m, ∀ p, isActiveAt updates[i] e p = isActiveAt m e p) ∧
      (∀ p, (slashedFlagAt updates[i] p).getD false = (slashedFlagAt m p).getD false) := by
  obtain ⟨mid, run, _, ledger, ⟨toLast⟩, _⟩ := branch
  obtain ⟨m, input, epochM, ⟨toM⟩⟩ := ledger.onRun i h
  obtain ⟨-, sets, active, slashed, ⟨toEnd⟩⟩ := input.facts pq
  refine ⟨m, ?_, ⟨pre.append toM⟩, ⟨toM⟩, ⟨toEnd.append toLast⟩, sets, active, slashed⟩
  rw [epochM]
  exact ledger.epochAt i h

/-- **A branch's last state holds each core that one of its updates wrote, at that core's epoch.**

The `j`-th update writes the core of the split's epoch plus `j + 2`.

No later update of the branch writes the same slot of the ring before the last state.

That needs the last state to be at most one epoch after the core's. -/
theorem coreSetAt_eq_written_of_fresh (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (j : ℕ) (h : j < updates.length) (t : Epoch)
    (same : t.toNat = (getCurrentEpoch split).toNat + j + 2)
    (fresh : (getCurrentEpoch last).toNat ≤ t.toNat + 1) :
    coreSetAt last pq t = updateWritten config pq updates[j] := by
  have lengthEq := branch.length_eq
  have lastBound : (getCurrentEpoch last).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have lengthLast : (getCurrentEpoch split).toNat + updates.length =
      (getCurrentEpoch last).toNat - 1 := by
    rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with e | e
    · rw [e] at lengthEq; omega
    · rw [e] at lengthEq; exact lengthEq
  by_cases inner : j + 1 < updates.length
  · obtain ⟨m, epochM, -, -, ⟨toLastM⟩, sets, -, -⟩ := branch.update_facts pre (j + 1) inner
    have epochU := branch.epoch_eq (j + 1) inner
    rw [← branch.read_succ j inner,
      coreSetAt_kept window pq toLastM (hi := (getCurrentEpoch last).toNat)
      (fun E lo hi => by omega) le_rfl, coreSetAt_eq_heldCore,
      eq_epoch_succ twoSlots m (t := t) (by omega)]
    have epochEq : getCurrentEpoch updates[j + 1] = getCurrentEpoch m :=
      UInt64.toNat_inj.mp (by omega)
    unfold updateRead heldCore
    rw [epochEq, sets]
  · obtain ⟨mid, run, churn, ledger, ⟨toLast⟩, midEpoch⟩ := branch
    have lastIndex : j + 1 = updates.length := by omega
    have chain : chainRead config pq split updates updates.length =
        updateWritten config pq updates[j] := by
      rw [← lastIndex]
      simp [chainRead, List.getElem?_eq_getElem h]
    have midNat := midEpoch
    rw [max_eq_right (by omega)] at midNat
    rw [← chain, ← ledger.lastNext,
      coreSetAt_kept window pq toLast (hi := (getCurrentEpoch last).toNat)
      (fun E lo hi => by omega) le_rfl, coreSetAt_eq_heldCore,
      eq_epoch_succ twoSlots mid (t := t) (by omega)]

/-- **A branch's last state holds each core that one of its updates wrote, at that core's epoch.**

The `j`-th update writes the core of the split's epoch plus `j + 2`.

A branch that ends at most three epochs after the split holds every one of them. -/
theorem coreSetAt_eq_written (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (short : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch split).toNat + 3)
    (j : ℕ) (h : j < updates.length) (t : Epoch)
    (same : t.toNat = (getCurrentEpoch split).toNat + j + 2) :
    coreSetAt last pq t = updateWritten config pq updates[j] :=
  branch.coreSetAt_eq_written_of_fresh window twoSlots pre j h t same (by omega)

/-- **A member that exits by the epoch of a branch update's written core is inactive from then on.**

It is in the core that the update reads, so it was active one epoch after the update's.

It is inactive one epoch later, slashed or not, so it exited in between.

So the branch's last state has it inactive from that epoch on. -/
theorem inactive_of_exited (window : RingWindow preset) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
    (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (i : ℕ) (h : i < updates.length) {v : ValidatorIndex}
    (read : v ∈ updateRead pq updates[i])
    (inactiveU : isActiveAt updates[i] (getCurrentEpoch updates[i] + 2) v.toNat = false)
    (t : Epoch) (lo : (getCurrentEpoch split).toNat + i + 2 ≤ t.toNat) :
    isActiveAt last t v.toNat = false := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have lengthEq := branch.length_eq
  have lastBound : (getCurrentEpoch last).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have spread : (getCurrentEpoch split).toNat + i + 2 ≤ (getCurrentEpoch last).toNat := by
    rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with e | e
    · rw [e] at lengthEq; omega
    · rw [e] at lengthEq; omega
  obtain ⟨m, epochM, ⟨toM⟩, -, ⟨toLastM⟩, sets, active, -⟩ := branch.update_facts pre i h
  have epochU := branch.epoch_eq i h
  have seed := window.seedRoom
  rw [window.lookahead, UInt64.toNat_one] at seed
  unfold updateRead heldCore at read
  rw [sets] at read
  set e1 := getCurrentEpoch updates[i] + 1 with he1
  set e2 := getCurrentEpoch updates[i] + 2 with he2
  have e1Nat : e1.toNat = (getCurrentEpoch split).toNat + i + 1 := by
    rw [he1, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega
  have e2Nat : e2.toNat = (getCurrentEpoch split).toNat + i + 2 := by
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
  -- The key is in the core of `e1` at `m`, so it is active there at `m`.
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
  simp only [isActiveAt, foundL, Option.map_some, Option.getD_some] at inactiveL ⊢
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeW
  simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at inactiveL ⊢
  obtain ⟨activated, current⟩ := activeW
  have activatedNat := UInt64.le_iff_toNat_le.mp activated
  have currentNat := UInt64.lt_iff_toNat_lt.mp current
  have exitLe : w.exitEpoch.toNat ≤ e2.toNat := by
    rcases inactiveL with notActivated | notBefore
    · exact absurd (UInt64.le_iff_toNat_le.mpr (by omega)) notActivated
    · exact Nat.le_of_not_lt fun lt => notBefore (UInt64.lt_iff_toNat_lt.mpr lt)
  exact .inr fun lt => by have := UInt64.lt_iff_toNat_lt.mp lt; omega

/-- **A key that left the candidates at a branch's update is inactive at the branch's last state.**

It is unslashed at the last state, so it left by its exit, and `inactive_of_exited` applies. -/
theorem inactive_of_left (window : RingWindow preset) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
    (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (i : ℕ) (h : i < updates.length) {v : ValidatorIndex}
    (read : v ∈ updateRead pq updates[i])
    (left : leftCandidates updates[i] (getCurrentEpoch updates[i] + 2) v = true)
    (clean : (slashedFlagAt last v.toNat).getD false = false)
    (t : Epoch) (lo : (getCurrentEpoch split).toNat + i + 2 ≤ t.toNat) :
    isActiveAt last t v.toNat = false := by
  refine branch.inactive_of_exited window genesis pre i h read ?_ t lo
  rcases leftCandidates_cases left with inactive | flagged
  · exact inactive
  -- A key slashed at the update would still be slashed at the last state.
  exfalso
  obtain ⟨m, -, -, -, ⟨toLastM⟩, -, -, slashed⟩ := branch.update_facts pre i h
  rw [slashed] at flagged
  obtain ⟨w0, foundM, flagM⟩ : ∃ w0, m.validators.data[v.toNat]? = some w0 ∧
      w0.slashed = true := by
    cases foundM : m.validators.data[v.toNat]? with
    | none => simp [slashedFlagAt, foundM] at flagged
    | some w0 => exact ⟨w0, rfl, by simpa [slashedFlagAt, foundM] using flagged⟩
  obtain ⟨w1, foundL, flagL⟩ := toLastM.slashedPersistence v.toNat w0 foundM flagM
  have foundL' : last.validators.data[v.toNat]? = some w1 := foundL
  simp [slashedFlagAt, foundL', flagL] at clean

/-- **A member of a branch update's read core is active at the last state, one epoch on.**

The `i`-th update reads the core of the split's epoch plus `i + 1`. -/
theorem active_of_read (window : RingWindow preset) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
    (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (i : ℕ) (h : i < updates.length) {v : ValidatorIndex}
    (read : v ∈ updateRead pq updates[i]) (t : Epoch)
    (same : t.toNat = (getCurrentEpoch split).toNat + i + 1) :
    isActiveAt last t v.toNat = true := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have lengthEq := branch.length_eq
  have lastBound : (getCurrentEpoch last).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have spread : (getCurrentEpoch split).toNat + i + 2 ≤ (getCurrentEpoch last).toNat := by
    rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with e | e
    · rw [e] at lengthEq; omega
    · rw [e] at lengthEq; omega
  obtain ⟨m, epochM, ⟨toM⟩, -, ⟨toLastM⟩, sets, -, -⟩ := branch.update_facts pre i h
  have epochU := branch.epoch_eq i h
  have seed := window.seedRoom
  rw [window.lookahead, UInt64.toNat_one] at seed
  unfold updateRead heldCore at read
  rw [sets] at read
  have e1 : getCurrentEpoch updates[i] + 1 = t := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e1] at read
  have fixedNat := activityFixedEpoch_toNat m
  have tFixed : t ≤ activityFixedEpoch m := UInt64.le_iff_toNat_le.mpr (by
    rw [fixedNat]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩)
  have wellFormed := toM.attestingSetsWellFormed window.seedRoom
    (AttestingSetsWellFormed.of_lt early g.state)
  have activeM : isActiveAt m t v.toNat = true := by
    cases readOk : getAttestingSet m pq t with
    | error _ =>
      rw [readOk] at read
      simp at read
    | ok set =>
      rw [readOk] at read
      have inMembers : v ∈ set.members := by
        simp only [AttestingSet.members_eq_mergeSort]
        exact (List.mergeSort_perm _ _).mem_iff.mpr
          (List.mem_append_left _ (List.mem_toFinset.mp read))
      have inside := wellFormed.inRange pq t set readOk v inMembers
      have found := Array.getElem?_eq_getElem inside
      exact isActiveAt_eq_true_iff.mpr ⟨_, found,
        wellFormed.active pq t set readOk v inMembers _ found⟩
  rw [activeKept_of_chainSteps_of_pq toLastM.chainSteps (Nat.le_trans (by decide) pq) t tFixed]
  exact activeM

/-- **A branch credits a key at most once.**

A key credited at the `i`-th update is inactive at the last state from two epochs on.

A later update reads a core one epoch after its own, so the key is not in it. -/
theorem not_read_of_left (window : RingWindow preset) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
    (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (i : ℕ) (h : i < updates.length) {v : ValidatorIndex}
    (read : v ∈ updateRead pq updates[i])
    (left : leftCandidates updates[i] (getCurrentEpoch updates[i] + 2) v = true)
    (clean : (slashedFlagAt last v.toNat).getD false = false)
    (j : ℕ) (hj : j < updates.length) (later : i < j) :
    v ∉ updateRead pq updates[j] := by
  intro readJ
  have lastBound : (getCurrentEpoch last).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have lengthEq := branch.length_eq
  have small : (getCurrentEpoch split).toNat + j + 1 < 2 ^ 64 := by
    rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with e | e
    · rw [e] at lengthEq; omega
    · rw [e] at lengthEq; omega
  have tNat : (UInt64.ofNat ((getCurrentEpoch split).toNat + j + 1) : Epoch).toNat =
      (getCurrentEpoch split).toNat + j + 1 := by
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have active := branch.active_of_read window genesis pre j hj readJ _ tNat
  have inactive := branch.inactive_of_left window genesis pre i h read left clean _
    (by rw [tNat]; omega)
  rw [active] at inactive
  exact absurd inactive (by decide)

/-- **A member of a branch update's read core is held along the branch's run.** -/
theorem held_of_read {pq : .pq ≤ fork} {g : ForkedBeaconState preset}
    {split last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
    (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (i : ℕ) (h : i < updates.length) {v : ValidatorIndex}
    (read : v ∈ updateRead pq updates[i]) : PinRunHeld config checks pq split last v := by
  obtain ⟨m, epochM, -, ⟨toM⟩, ⟨toLastM⟩, sets, -, -⟩ := branch.update_facts pre i h
  have epochU := branch.epoch_eq i h
  have epochEq : getCurrentEpoch updates[i] = getCurrentEpoch m :=
    UInt64.toNat_inj.mp (by omega)
  have readEq : updateRead pq updates[i] = coreSetAt m pq (getCurrentEpoch m + 1) := by
    rw [coreSetAt_eq_heldCore, ← epochEq]
    exact heldCore_congr (sets _)
  rw [readEq] at read
  exact ⟨m, ⟨toM⟩, ⟨toLastM⟩, Finset.mem_union_right _ read⟩

end PinBranchUpdates

/-- **A member that leaves a ledger's next core was dropped active, or is inactive by the end.**

`Run.CoreLedger.departed` finds the update that dropped it.

If the member is inactive at the epoch that update writes, it was active one epoch before.

So its exit falls in between.

Both epochs are within the update's fixed epoch, so the run's end keeps that exit.

So the member is inactive at the end from that epoch on. -/
theorem Run.CoreLedger.leaves (window : RingWindow preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {pq : .pq ≤ fork} {source state : BeaconState preset fork}
    (toSource : Run config checks g ⟨fork, source⟩)
    {run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩} {churn : ℕ}
    {updates : List (BeaconState preset fork)} {v : ValidatorIndex}
    (ledger : Run.CoreLedger pq run state churn updates)
    (start : v ∈ heldCore pq source (getCurrentEpoch source + 1))
    (gone : v ∉ heldCore pq state (getCurrentEpoch state + 1)) :
    ∃ i, ∃ h : i < updates.length,
      v ∈ updateRead pq updates[i] ∧ v ∉ updateWritten config pq updates[i] ∧
      ((∃ validator, updates[i].validators.data[v.toNat]? = some validator ∧
          isActiveValidator validator (getCurrentEpoch updates[i] + 2) = true) ∨
        ∀ t : Epoch, (getCurrentEpoch source).toNat + i + 2 ≤ t.toNat →
          isActiveAt state t v.toNat = false) := by
  obtain ⟨i, h, read, notWritten⟩ := ledger.departed start gone
  refine ⟨i, h, read, notWritten, ?_⟩
  by_cases active : ∃ validator, updates[i].validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch updates[i] + 2) = true
  · exact .inl active
  right
  intro t lo
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have epochU := ledger.epochAt i h
  have tBound : t.toNat < 2 ^ 64 := UInt64.toNat_lt _
  obtain ⟨m, input, epochM, ⟨toM⟩⟩ := ledger.onRun i h
  obtain ⟨-, sets, kept, -, ⟨toLast⟩⟩ := input.facts pq
  have seed := window.seedRoom
  rw [window.lookahead, UInt64.toNat_one] at seed
  unfold updateRead heldCore at read
  rw [sets] at read
  set e1 := getCurrentEpoch updates[i] + 1 with he1
  set e2 := getCurrentEpoch updates[i] + 2 with he2
  have e1Nat : e1.toNat = (getCurrentEpoch source).toNat + i + 1 := by
    rw [he1, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega
  have e2Nat : e2.toNat = (getCurrentEpoch source).toNat + i + 2 := by
    rw [he2, UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have mNat : (getCurrentEpoch m).toNat = (getCurrentEpoch source).toNat + i := by
    rw [epochM]; exact epochU
  have fixedNat := activityFixedEpoch_toNat m
  have e1Fixed : e1 ≤ activityFixedEpoch m := UInt64.le_iff_toNat_le.mpr (by
    rw [fixedNat]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩)
  have e2Fixed : e2 ≤ activityFixedEpoch m := UInt64.le_iff_toNat_le.mpr (by
    rw [fixedNat]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩)
  -- The member is in the core of `e1` at `m`, so it is active there at `m`.
  have wellFormed := (toSource.append toM).attestingSetsWellFormed window.seedRoom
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
  have keptRun := activeKept_of_chainSteps_of_pq toLast.chainSteps (Nat.le_trans (by decide) pq)
  have activeL : isActiveAt state e1 v.toNat = true := by
    rw [keptRun e1 e1Fixed]
    exact activeM
  obtain ⟨w, foundL, activeW⟩ := isActiveAt_eq_true_iff.mp activeL
  -- It is not active at `e2` at the update, so not at `m`, so not at the end.
  have inactiveU : isActiveAt updates[i] e2 v.toNat = false := by
    unfold isActiveAt
    cases found : updates[i].validators.data[v.toNat]? with
    | none => rfl
    | some val =>
      simp only [Option.map_some, Option.getD_some]
      cases act : isActiveValidator val e2
      · rfl
      · exact absurd ⟨val, found, act⟩ active
  have inactiveL : isActiveAt state e2 v.toNat = false := by
    rw [keptRun e2 e2Fixed, ← kept e2 e2Fixed]
    exact inactiveU
  simp only [isActiveAt, foundL, Option.map_some, Option.getD_some] at inactiveL ⊢
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeW
  simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at inactiveL ⊢
  obtain ⟨activated, current⟩ := activeW
  have activatedNat := UInt64.le_iff_toNat_le.mp activated
  have currentNat := UInt64.lt_iff_toNat_lt.mp current
  have exitLe : w.exitEpoch.toNat ≤ e2.toNat := by
    rcases inactiveL with notActivated | notBefore
    · exact absurd (UInt64.le_iff_toNat_le.mpr (by omega)) notActivated
    · exact Nat.le_of_not_lt fun lt => notBefore (UInt64.lt_iff_toNat_lt.mpr lt)
  exact .inr fun lt => by have := UInt64.lt_iff_toNat_lt.mp lt; omega

end EthLib.Consensus.Models.Network
