module

public import EthLib.Consensus.Proofs.Transition.AttesterRecords
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Base.Proofs.FilterM
import EthLib.Base.Proofs.Toolchain.ListControl
import EthLib.Base.Proofs.MapM

/-!
# Proofs: from PQ, the epoch transition keeps who attests near the current epoch

From PQ a validator attests at an epoch while it is active and its first record covers the epoch.

The epoch transition at the current epoch `c` keeps who attests from `c - 1` to the fixed epoch:

- The prune drops only records that end by `c - 1`, or of validators that exit by then.
- A move to the attesting set appends a record that starts after the fixed epoch.
- A replacement ends the replaced record when the entrant's first record starts.
  That start is after the fixed epoch, and the replaced record ended later still.
- No other step writes a record.

Activity up to the fixed epoch comes from the activity of the epoch transition.

The results are `processEpoch_attesting` and `processEpoch_attesting_of`.

They rest on `processEpoch_recordAt`, which follows the first records through the epoch transition.

Its traversal uses helpers in the namespace `AttestingKept`, which are public too:

- `Covers`, and `Agree` with its laws: record lists that agree on the records covering an epoch.
- `RecordAt` and `isAttestingValidator_iff`: who attests, by the first record of each validator.
- `agree_moveToAttestingSet`, `agree_replaceAttestingValidator` and `agree_processSeatUpdates`.
- `find?_of_hasSeat`, `starts_of_newcomer` and `mem_holders_of_outside`, for the seat updates.
- `Marks` and its laws: steps that keep the records, the slot and each activation epoch.
- `marks_setValidatorAt`, `marks_setValidator`, `marks_initiateValidatorExit`.
- `marks_updateRegistryEntryElectra`, `marks_exitUnseatedEntrants`.
- `Marks.follow` and `Marks.recordAt`.
- `prune_recordAt_of` and `prune_recordAt`, for the prune.
- `registry_marks`, for the registry updates, and `seatPass_recordAt`, for the seat pass.
- `addValidatorToRegistry_records`, for the pending deposits.
- `PendingStep` and its laws, `pendingStep_applyPendingDeposit` and `pendingDeposits_agree`.
- `passPendingConsolidations_records`, for the pending consolidations.
- `EpochStage.Edge.attesterRecords` and `EpochStage.Edge.beforeRegistry`, for each stage.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {state after : BeaconState preset fork}

namespace AttestingKept

/-! ## Records that agree at an epoch -/

/-- A record covers an epoch: it starts by the epoch and ends after it. -/
def Covers (epoch : Epoch) (r : AttesterRecord) : Prop :=
  r.attesterActivationEpoch ≤ epoch ∧ epoch < r.attesterExitEpoch

/-- A later list of records agrees with an earlier one at an epoch.

It keeps the earlier records in place, with their validators and starts.

Where it changes an end, both ends are after the epoch.

Each record it appends starts after the epoch. -/
structure Agree (epoch : Epoch) (xs ys : List AttesterRecord) : Prop where
  length_le : xs.length ≤ ys.length
  index : ∀ n (h : n < xs.length), (ys[n]'(Nat.lt_of_lt_of_le h length_le)).validatorIndex =
    xs[n].validatorIndex
  start : ∀ n (h : n < xs.length),
    (ys[n]'(Nat.lt_of_lt_of_le h length_le)).attesterActivationEpoch =
      xs[n].attesterActivationEpoch
  stop : ∀ n (h : n < xs.length),
    (ys[n]'(Nat.lt_of_lt_of_le h length_le)).attesterExitEpoch = xs[n].attesterExitEpoch ∨
      epoch < (ys[n]'(Nat.lt_of_lt_of_le h length_le)).attesterExitEpoch ∧
        epoch < xs[n].attesterExitEpoch
  appended : ∀ n (h : n < ys.length), xs.length ≤ n → epoch < ys[n].attesterActivationEpoch

theorem Agree.refl (epoch : Epoch) (xs : List AttesterRecord) : Agree epoch xs xs :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .inl rfl,
    fun _ h late => absurd h (Nat.not_lt_of_le late)⟩

theorem Agree.trans {epoch : Epoch} {xs ys zs : List AttesterRecord} (one : Agree epoch xs ys)
    (two : Agree epoch ys zs) : Agree epoch xs zs := by
  refine ⟨Nat.le_trans one.length_le two.length_le, fun n h => ?_, fun n h => ?_,
    fun n h => ?_, fun n h late => ?_⟩
  · exact (two.index n (Nat.lt_of_lt_of_le h one.length_le)).trans (one.index n h)
  · exact (two.start n (Nat.lt_of_lt_of_le h one.length_le)).trans (one.start n h)
  · rcases two.stop n (Nat.lt_of_lt_of_le h one.length_le) with same | ⟨late₂, late₁⟩
    · rcases one.stop n h with same' | ⟨late₁', late₀⟩
      · exact .inl (same.trans same')
      · exact .inr ⟨same ▸ late₁', late₀⟩
    · rcases one.stop n h with same' | ⟨_, late₀⟩
      · exact .inr ⟨late₂, same' ▸ late₁⟩
      · exact .inr ⟨late₂, late₀⟩
  · by_cases inside : n < ys.length
    · rw [two.start n inside]
      exact one.appended n inside late
    · exact two.appended n h (Nat.le_of_not_lt inside)

/-- An appended record that starts after the epoch keeps the agreement. -/
theorem Agree.append {epoch : Epoch} {xs ys : List AttesterRecord} (agree : Agree epoch xs ys)
    {r : AttesterRecord} (late : epoch < r.attesterActivationEpoch) :
    Agree epoch xs (ys ++ [r]) := by
  have size (n : Nat) (h : n < xs.length) : n < ys.length :=
    Nat.lt_of_lt_of_le h agree.length_le
  refine ⟨Nat.le_trans agree.length_le (by simp), fun n h => ?_, fun n h => ?_, fun n h => ?_,
    fun n h far => ?_⟩
  · rw [List.getElem_append_left (size n h)]
    exact agree.index n h
  · rw [List.getElem_append_left (size n h)]
    exact agree.start n h
  · rw [List.getElem_append_left (size n h)]
    exact agree.stop n h
  · by_cases inside : n < ys.length
    · rw [List.getElem_append_left inside]
      exact agree.appended n inside far
    · simp only [List.length_append, List.length_singleton] at h
      have last : n = ys.length := by omega
      subst last
      simpa using late

/-- A new end after the epoch, at a record that ends after the epoch, keeps the agreement. -/
theorem Agree.set {epoch : Epoch} {xs ys : List AttesterRecord} (agree : Agree epoch xs ys)
    {k : Nat} {x : Epoch} (late : epoch < x)
    (ends : ∀ h : k < ys.length, epoch < ys[k].attesterExitEpoch) :
    Agree epoch xs (ys.modify k fun r => { r with attesterExitEpoch := x }) := by
  have size (n : Nat) (h : n < xs.length) : n < ys.length :=
    Nat.lt_of_lt_of_le h agree.length_le
  refine ⟨by simpa using agree.length_le, fun n h => ?_, fun n h => ?_, fun n h => ?_,
    fun n h far => ?_⟩
  · rw [List.getElem_modify]
    split <;> exact agree.index n h
  · rw [List.getElem_modify]
    split <;> exact agree.start n h
  · rw [List.getElem_modify]
    split
    · rename_i same
      subst same
      refine .inr ⟨late, ?_⟩
      rcases agree.stop k h with kept | ⟨_, old⟩
      · exact kept ▸ ends (size k h)
      · exact old
    · exact agree.stop n h
  · simp only [List.length_modify] at h
    rw [List.getElem_modify]
    split <;> exact agree.appended n h far

/-- Agreeing lists agree on whether the first record of a validator covers the epoch. -/
theorem Agree.covers_iff {epoch : Epoch} {xs ys : List AttesterRecord} (agree : Agree epoch xs ys)
    (index : ValidatorIndex) :
    (∃ r, xs.find? (·.validatorIndex == index) = some r ∧ Covers epoch r) ↔
      ∃ r, ys.find? (·.validatorIndex == index) = some r ∧ Covers epoch r := by
  have size (n : Nat) (h : n < xs.length) : n < ys.length :=
    Nat.lt_of_lt_of_le h agree.length_le
  -- Before the earlier list ends, both lists name the same validators.
  have before (n : Nat) (h : n < xs.length) :
      ((ys[n]'(size n h)).validatorIndex == index) = (xs[n].validatorIndex == index) := by
    rw [agree.index n h]
  cases found : xs.find? (fun r => r.validatorIndex == index) with
  | some r =>
    obtain ⟨hit, j, hj, rfl, earlier⟩ := List.find?_eq_some_iff_getElem.mp found
    have found' : ys.find? (·.validatorIndex == index) = some (ys[j]'(size j hj)) := by
      refine List.find?_eq_some_iff_getElem.mpr ⟨by rw [before j hj]; exact hit, j, size j hj, rfl,
        fun n hn => ?_⟩
      rw [before n (Nat.lt_trans hn hj)]
      exact earlier n hn
    rw [found']
    simp only [Option.some.injEq, exists_eq_left', Covers]
    rw [agree.start j hj]
    rcases agree.stop j hj with same | ⟨late, late'⟩
    · rw [same]
    · exact ⟨fun ⟨low, _⟩ => ⟨low, late⟩, fun ⟨low, _⟩ => ⟨low, late'⟩⟩
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists, not_and]
    intro r found' covers
    obtain ⟨hit, j, hj, rfl, -⟩ := List.find?_eq_some_iff_getElem.mp found'
    by_cases inside : j < xs.length
    · have miss := List.find?_eq_none.mp found xs[j] (List.getElem_mem inside)
      rw [← before j inside] at miss
      exact miss hit
    · exact absurd covers.1 (UInt64.not_le.mpr (agree.appended j hj (Nat.le_of_not_lt inside)))

/-- A validator's first record that ends after the epoch has an agreeing first record that does. -/
theorem Agree.ends {epoch : Epoch} {xs ys : List AttesterRecord} (agree : Agree epoch xs ys)
    {index : ValidatorIndex} {r : AttesterRecord}
    (found : xs.find? (·.validatorIndex == index) = some r) (late : epoch < r.attesterExitEpoch) :
    ∃ k, ∃ h : k < ys.length, ys.findIdx? (·.validatorIndex == index) = some k ∧
      epoch < ys[k].attesterExitEpoch := by
  have size (n : Nat) (h : n < xs.length) : n < ys.length :=
    Nat.lt_of_lt_of_le h agree.length_le
  obtain ⟨hit, j, hj, rfl, earlier⟩ := List.find?_eq_some_iff_getElem.mp found
  refine ⟨j, size j hj, List.findIdx?_eq_some_iff_getElem.mpr ⟨size j hj, ?_, fun n hn => ?_⟩, ?_⟩
  · rw [agree.index j hj]; exact hit
  · rw [agree.index n (Nat.lt_trans hn hj)]; simpa using earlier n hn
  · rcases agree.stop j hj with same | ⟨late', _⟩
    · exact same ▸ late
    · exact late'

/-- Each record of a validator whose earlier records start after the epoch starts after it. -/
theorem Agree.starts {epoch : Epoch} {xs ys : List AttesterRecord} (agree : Agree epoch xs ys)
    {index : ValidatorIndex}
    (late : ∀ r ∈ xs, r.validatorIndex = index → epoch < r.attesterActivationEpoch) :
    ∀ r ∈ ys, r.validatorIndex = index → epoch < r.attesterActivationEpoch := by
  intro r member named
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem member
  by_cases inside : n < xs.length
  · rw [agree.start n inside]
    exact late xs[n] (List.getElem_mem inside) ((agree.index n inside).symm.trans named)
  · exact agree.appended n hn (Nat.le_of_not_lt inside)


/-! ## The record writes of an epoch -/

/-- The first record of a validator covers an epoch. -/
def RecordAt (s : BeaconState preset fork) (pq : .pq ≤ fork) (index : ValidatorIndex)
    (epoch : Epoch) : Prop :=
  ∃ r, (records s pq).find? (·.validatorIndex == index) = some r ∧ Covers epoch r

/-- A validator attests at an epoch exactly when its first record covers it and it is active. -/
theorem isAttestingValidator_iff {s : BeaconState preset fork} {pq : .pq ≤ fork}
    {index : ValidatorIndex} {epoch : Epoch} :
    isAttestingValidator s pq index epoch = true ↔
      RecordAt s pq index epoch ∧ isActiveAt s epoch index.toNat = true := by
  have first : getAttesterRecord? s pq index =
      (records s pq).find? (·.validatorIndex == index) := by
    unfold getAttesterRecord? records
    rw [← Array.find?_toList]
  rw [isAttestingValidator_eq_true_iff pq, RecordAt, first]
  constructor
  · rintro ⟨r, v, found, read, active, low, high⟩
    exact ⟨⟨r, found, low, high⟩, by simp [isActiveAt, read, active]⟩
  · rintro ⟨⟨r, found, low, high⟩, active⟩
    cases read : s.validators.data[index.toNat]? with
    | none => simp [isActiveAt, read] at active
    | some v => exact ⟨r, v, found, rfl, by simpa [isActiveAt, read] using active, low, high⟩

/-- An epoch up to the fixed epoch of a state is before every booking from it. -/
private theorem lt_of_booking {s : BeaconState preset fork} {epoch b : Epoch}
    (fixed : epoch.toNat ≤ (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (booked : (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ b.toNat) :
    epoch < b :=
  UInt64.lt_iff_toNat_lt.mpr (by omega)

/-- A move to the attesting set appends a record that starts after the epoch. -/
theorem agree_moveToAttestingSet {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {index : ValidatorIndex} {balance : Gwei} {b epoch : Epoch}
    (fixed : epoch.toNat ≤ (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (moved : moveToAttestingSet config s pq index balance = .ok (t, b)) :
    t.slot = s.slot ∧ Agree epoch (records s pq) (records t pq) := by
  obtain ⟨appended, -, -, first, slot⟩ := moveToAttestingSet_records moved
  rw [appended]
  exact ⟨slot, (Agree.refl _ _).append (lt_of_booking fixed first)⟩

/-- A replacement keeps the agreement under two conditions.

The entrant's records start after the epoch.

The first record of the replaced validator ends after the epoch. -/
theorem agree_replaceAttestingValidator {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {replaced index : ValidatorIndex} {balance : Gwei} {epoch : Epoch}
    (fixed : epoch.toNat ≤ (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (entrant : ∀ r ∈ records s pq, r.validatorIndex = index → epoch < r.attesterActivationEpoch)
    (holder : ∀ k (h : k < (records s pq).length),
      (records s pq).findIdx? (·.validatorIndex == replaced) = some k →
        epoch < (records s pq)[k].attesterExitEpoch)
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    t.slot = s.slot ∧ Agree epoch (records s pq) (records t pq) := by
  unfold replaceAttestingValidator at replace
  obtain ⟨⟨m, b⟩, moved, rest⟩ := bind_ok_iff.mp replace
  obtain ⟨appended, -, -, first, slot⟩ := moveToAttestingSet_records moved
  have late : epoch < b := lt_of_booking fixed first
  have agreeM : Agree epoch (records s pq) (records m pq) := by
    rw [appended]
    exact (Agree.refl _ _).append late
  dsimp only at rest
  split at rest
  case h_2 => simp [throw, throwThe, MonadExceptOf.throw] at rest
  rename_i e entering
  -- The entrant's first record starts after the epoch.
  have start : epoch < e.attesterActivationEpoch := by
    unfold getAttesterRecord? at entering
    rw [← Array.find?_toList] at entering
    exact agreeM.starts entrant e (List.mem_of_find?_eq_some entering)
      (by simpa using List.find?_some entering)
  split at rest
  case h_2 => simp [throw, throwThe, MonadExceptOf.throw] at rest
  rename_i k position
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  refine ⟨slot, ?_⟩
  have listed : records { m with attesterRecords := fun _ => ⟨(m.attesterRecords pq).data.modify k
      fun record => { record with attesterExitEpoch := e.attesterActivationEpoch }⟩ } pq =
      (records m pq).modify k fun record =>
        { record with attesterExitEpoch := e.attesterActivationEpoch } := by
    unfold records
    exact Array.toList_modify
  rw [listed]
  refine agreeM.set start fun hk => ?_
  -- The replaced validator's first record ends after the epoch.
  have onList : (records m pq).findIdx? (·.validatorIndex == replaced) = some k := by
    unfold records
    rcases hdata : (m.attesterRecords pq).data with ⟨l⟩
    rw [hdata] at position
    simpa using position
  revert hk
  rw [appended] at onList ⊢
  intro hk
  rw [List.findIdx?_eq_some_iff_getElem] at onList
  obtain ⟨_, hit, earlier⟩ := onList
  by_cases inside : k < (records s pq).length
  · rw [List.getElem_append_left inside]
    refine holder k inside (List.findIdx?_eq_some_iff_getElem.mpr ⟨inside, ?_, fun j hj => ?_⟩)
    · simpa [List.getElem_append_left inside] using hit
    · simpa [List.getElem_append_left (Nat.lt_trans hj inside)] using earlier j hj
  · have last : k = (records s pq).length := by simp at hk; omega
    subst last
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact UInt64.lt_of_lt_of_le late (UInt64.le_iff_toNat_le.mpr (by
      have := b.toNat_lt_size
      simp only [UInt64.size] at this
      change _ ≤ 2 ^ 64 - 1
      omega))


/-- A seat holder's first record has no attester exit. -/
theorem find?_of_hasSeat {s : BeaconState preset fork} {pq : .pq ≤ fork} {index : ValidatorIndex}
    (seat : hasSeat s pq index = true) :
    ∃ r, (records s pq).find? (·.validatorIndex == index) = some r ∧
      r.attesterExitEpoch = FAR_FUTURE_EPOCH := by
  unfold hasSeat at seat
  split at seat
  · rename_i r _ found _
    unfold getAttesterRecord? at found
    rw [← Array.find?_toList] at found
    simp only [Bool.and_eq_true, beq_iff_eq] at seat
    exact ⟨r, found, seat.1⟩
  · cases seat

/-- A seat candidate without a seat has records only after each epoch before `FAR_FUTURE_EPOCH`.

A refill candidate has no record, and an entrant's records start at `FAR_FUTURE_EPOCH`. -/
theorem starts_of_newcomer {s : BeaconState preset fork} {pq : .pq ≤ fork} {epoch : Epoch}
    (follow : RecordsFollowActivation s pq) (far : epoch < FAR_FUTURE_EPOCH)
    {index : ValidatorIndex} (candidate : isSeatCandidate s pq index = true)
    (outside : (getSeatHolders s pq).contains index = false) :
    ∀ r ∈ records s pq, r.validatorIndex = index → epoch < r.attesterActivationEpoch := by
  intro r member named
  unfold isSeatCandidate at candidate
  split at candidate
  · cases candidate
  rename_i v found
  have choice := (Bool.and_eq_true_iff.mp candidate).2
  rcases Bool.or_eq_true_iff.mp choice with seatOrRefill | entrant
  · rcases Bool.or_eq_true_iff.mp seatOrRefill with seat | refill
    · -- A seat holder is among the holders.
      have listed : index ∈ getAttesterIndices s pq := by
        unfold hasSeat at seat
        split at seat
        · rename_i _ _ recordFound _
          exact mem_getAttesterIndices_of_getAttesterRecord? recordFound
        · cases seat
      have held : (getSeatHolders s pq).contains index = true := by
        simp [getSeatHolders, List.mem_filter, listed, seat]
      rw [held] at outside
      cases outside
    · -- A refill candidate has no record.
      unfold isRefillCandidate at refill
      rw [found] at refill
      have listed : index ∈ getAttesterIndices s pq :=
        List.mem_map.mpr ⟨r, by simpa [records] using member, named⟩
      have absent := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp refill).1).1).2
      simp [listed] at absent
  · -- An entrant is not activated, so its records start at `FAR_FUTURE_EPOCH`.
    have eligible := (Bool.and_eq_true_iff.mp entrant).2
    obtain ⟨w, read, follows⟩ := follow r member
    rw [named, found, Option.some.injEq] at read
    subst read
    have unactivated : v.activationEpoch = FAR_FUTURE_EPOCH := by
      simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        at eligible
      exact eligible.2
    rw [(follows unactivated).1]
    exact far

/-- The holders that a newcomer displaces are holders. -/
theorem mem_holders_of_outside {s : BeaconState preset fork} {pq : .pq ≤ fork}
    {candidates : List ValidatorIndex} {epoch : Epoch} {outside : List (Gwei × ValidatorIndex)}
    (computed : candidates.filterMapM (fun index => do
        let validator ← getValidator s index
        if validator.exitEpoch == FAR_FUTURE_EPOCH && isAttestingValidator s pq index epoch then
          return some (validator.effectiveBalance, index)
        else return none) = .ok outside)
    {entry : Gwei × ValidatorIndex} (member : entry ∈ outside) : entry.2 ∈ candidates := by
  let g (index : ValidatorIndex) : Option (Gwei × ValidatorIndex) :=
    match getValidator s index with
    | .ok validator =>
      if validator.exitEpoch == FAR_FUTURE_EPOCH && isAttestingValidator s pq index epoch then
        some (validator.effectiveBalance, index)
      else none
    | .error _ => none
  have same := eq_filterMap_of_filterMapM_ok (g := g) (fun index _ y read => by
    simp only [bind, Except.bind] at read
    cases found : getValidator s index with
    | error => rw [found] at read; cases read
    | ok validator =>
      rw [found] at read
      simp only [g, found]
      dsimp only at read
      by_cases c : (validator.exitEpoch == FAR_FUTURE_EPOCH &&
          isAttestingValidator s pq index epoch) = true
      · simp only [c, ↓reduceIte] at read ⊢
        exact Except.ok.inj read
      · simp only [c, Bool.false_eq_true, ↓reduceIte] at read ⊢
        exact Except.ok.inj read) computed
  rw [same, List.mem_filterMap] at member
  obtain ⟨index, listed, chosen⟩ := member
  simp only [g] at chosen
  split at chosen
  · split at chosen
    · cases chosen
      exact listed
    · cases chosen
  · cases chosen

/-- The seat updates keep the agreement at an epoch up to the fixed epoch.

Each newcomer's records start after the epoch.

Each displaced holder's first record has no attester exit. -/
theorem agree_processSeatUpdates {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch}
    (fixed : epoch.toNat ≤ (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (far : epoch < FAR_FUTURE_EPOCH) (follow : RecordsFollowActivation s pq)
    (computed : processSeatUpdates config s pq = .ok t) :
    t.slot = s.slot ∧ Agree epoch (records s pq) (records t pq) := by
  -- The invariant of both folds, read against the state before the seat updates.
  let Holds (u : BeaconState preset fork) : Prop :=
    u.slot = s.slot ∧ Agree epoch (records s pq) (records u pq)
  have epochOf {u : BeaconState preset fork} (held : Holds u) :
      getCurrentEpoch u = getCurrentEpoch s := by
    simp only [getCurrentEpoch, held.1]
  unfold processSeatUpdates at computed
  obtain ⟨limit, -, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact ⟨rfl, .refl _ _⟩
  dsimp only at computed
  obtain ⟨outside, outsideOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seated, seatedOk, replacedOk⟩ := bind_ok_iff.mp computed
  have afterMoves : Holds seated := by
    refine foldlM_ok_invariant Holds (fun u index v held step => ?_) ⟨rfl, .refl _ _⟩ seatedOk
    obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
    obtain ⟨⟨w, b⟩, moved, done⟩ := bind_ok_iff.mp step
    cases done
    obtain ⟨slot, agree⟩ := agree_moveToAttestingSet (by rw [epochOf held]; exact fixed) moved
    exact ⟨slot.trans held.1, held.2.trans agree⟩
  refine foldlM_ok_invariant_of_mem Holds (fun u pair v mem held step => ?_) afterMoves
    replacedOk
  obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
  obtain ⟨newcomer, displaced⟩ := List.of_mem_zip mem
  -- The newcomer's records start after the epoch.
  have entrant := held.2.starts (by
    have member := List.mem_of_mem_drop newcomer
    rw [List.mem_filter] at member
    have candidate : isSeatCandidate s pq pair.1 = true := by
      have := List.mem_of_mem_take member.1
      rw [List.mem_mergeSort, List.mem_filter] at this
      exact this.2
    exact starts_of_newcomer follow far candidate (by simpa using member.2))
  -- The displaced holder's first record ends after the epoch.
  have holder : ∀ k (h : k < (records u pq).length),
      (records u pq).findIdx? (·.validatorIndex == pair.2) = some k →
        epoch < (records u pq)[k].attesterExitEpoch := by
    intro k h position
    rw [List.mem_map] at displaced
    obtain ⟨entry, listed, named⟩ := displaced
    have holding := mem_holders_of_outside outsideOk (List.mem_mergeSort.mp listed)
    rw [named, List.mem_filter] at holding
    have seat : hasSeat s pq pair.2 = true := (List.mem_filter.mp holding.1).2
    obtain ⟨r, found, noExit⟩ := find?_of_hasSeat seat
    obtain ⟨k', h', position', late⟩ := held.2.ends found (by rw [noExit]; exact far)
    rw [position] at position'
    cases position'
    exact late
  obtain ⟨slot, agree⟩ := agree_replaceAttestingValidator
    (by rw [epochOf held]; exact fixed) entrant holder step
  exact ⟨slot.trans held.1, held.2.trans agree⟩


/-! ## The registry updates -/

/-- A step that keeps the records and the slot, and each validator's activation epoch. -/
def Marks (s t : BeaconState preset fork) : Prop :=
  t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot ∧
    ∀ (p : Nat) (w : Validator), s.validators.data[p]? = some w →
      ∃ v, t.validators.data[p]? = some v ∧ v.activationEpoch = w.activationEpoch

theorem Marks.refl (s : BeaconState preset fork) : Marks s s :=
  ⟨rfl, rfl, fun _ w found => ⟨w, found, rfl⟩⟩

theorem Marks.trans {s m t : BeaconState preset fork} (one : Marks s m) (two : Marks m t) :
    Marks s t := by
  refine ⟨two.1.trans one.1, two.2.1.trans one.2.1, fun p w found => ?_⟩
  obtain ⟨u, found', same⟩ := one.2.2 p w found
  obtain ⟨v, found'', same'⟩ := two.2.2 p u found'
  exact ⟨v, found'', same'.trans same⟩

/-- A step that keeps the registry, the records and the slot keeps the marks. -/
theorem Marks.of_eq {s t : BeaconState preset fork} (validators : t.validators = s.validators)
    (records : t.attesterRecords = s.attesterRecords) (slot : t.slot = s.slot) : Marks s t :=
  ⟨records, slot, fun _ w found => ⟨w, by rw [validators]; exact found, rfl⟩⟩

/-- A validator write that keeps the activation epoch keeps the marks. -/
theorem marks_setValidatorAt {s t : BeaconState preset fork} {position : Nat}
    {old new : Validator} (found : s.validators.data[position]? = some old)
    (set : s.setValidatorAt position new = .ok t)
    (same : new.activationEpoch = old.activationEpoch) : Marks s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, rfl, fun p w read => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  by_cases here : p = position
  · subst here
    rw [found, Option.some.injEq] at read
    subst read
    exact ⟨new, by simp [inside], same⟩
  · exact ⟨w, by rw [Array.getElem?_set_ne inside (Ne.symm here)]; exact read, rfl⟩

theorem marks_setValidator {s t : BeaconState preset fork} {index : ValidatorIndex}
    {old new : Validator} (found : getValidator s index = .ok old)
    (set : s.setValidator index new = .ok t)
    (same : new.activationEpoch = old.activationEpoch) : Marks s t :=
  marks_setValidatorAt (getValidator_eq_ok_iff.mp found)
    (by rwa [← setValidator_eq_setValidatorAt]) same

/-- An exit keeps the records and the activation epochs. -/
theorem marks_initiateValidatorExit {s t : BeaconState preset fork} {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) : Marks s t := by
  obtain ⟨v, found, ⟨-, rfl⟩ | ⟨-, queued, _, _, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  have kept : queued.validators = s.validators ∧ queued.attesterRecords = s.attesterRecords ∧
      queued.slot = s.slot := by
    unfold exitQueue at queue
    split at queue
    · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
      exact ⟨rfl, rfl, rfl⟩
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
      obtain ⟨_, -, rfl, -⟩ := queue
      exact ⟨rfl, rfl, rfl⟩
  have churned : Marks s queued := .of_eq kept.1 kept.2.1 kept.2.2
  have found' : getValidator queued index = .ok v := by
    rw [getValidator_eq_ok_iff] at found ⊢
    rw [kept.1]
    exact found
  exact churned.trans (marks_setValidator found' set rfl)

/-- From PQ, a registry entry update keeps the records and the activation epochs. -/
theorem marks_updateRegistryEntryElectra (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    {activation : Epoch} {position : Nat}
    (computed : updateRegistryEntryElectra config activation s position = .ok t) :
    Marks s t := by
  unfold updateRegistryEntryElectra at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  have read := getValidatorAt_eq_ok_iff.mp (liftAccessor_ok.mp found)
  dsimp only at computed
  split at computed
  · obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
    exact marks_setValidatorAt read (liftAccessor_ok.mp set) rfl
  split at computed
  · obtain ⟨_, -, exited⟩ := bind_ok_iff.mp computed
    exact marks_initiateValidatorExit (liftAccessor_ok.mp exited)
  split at computed
  · rename_i early
    exact absurd (of_decide_eq_true (Bool.and_eq_true_iff.mp early).1) (Nat.not_lt_of_le pq)
  · cases computed
    exact .refl _

/-- The exits of unseated entrants keep the records and the activation epochs. -/
theorem marks_exitUnseatedEntrants {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : exitUnseatedEntrants config s pq = .ok t) : Marks s t := by
  unfold exitUnseatedEntrants at computed
  refine foldlM_ok_invariant (Marks s) (fun u position v held step => ?_) (.refl s) computed
  obtain ⟨w, found, step⟩ := bind_ok_iff.mp step
  have read := getValidatorAt_eq_ok_iff.mp found
  -- A validator already exiting is kept.
  split at step
  · cases step
    exact held
  -- The test for an unregistered entrant reads the state and writes nothing.
  have exitOrKeep : ∀ unregistered : Bool,
      (if (unregistered || isEligibleForActivation u w) = true then do
          let withdrawableEpoch ←
            liftArith (Uint64.addChecked (getCurrentEpoch s)
              config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
          u.setValidatorAt position { w with exitEpoch := getCurrentEpoch s, withdrawableEpoch }
        else pure u) = .ok v → Marks s v := by
    intro unregistered computed
    split at computed
    · obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
      exact held.trans (marks_setValidatorAt read set rfl)
    · cases computed
      exact held
  dsimp only at step
  split at step
  · obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
    exact exitOrKeep _ step
  · exact exitOrKeep _ step

/-- The marks keep the records' following of activation. -/
theorem Marks.follow {s t : BeaconState preset fork} {pq : .pq ≤ fork} (marks : Marks s t)
    (follow : RecordsFollowActivation s pq) : RecordsFollowActivation t pq := by
  intro r member
  have same : records t pq = records s pq := by simp [records, marks.1]
  rw [same] at member
  obtain ⟨w, found, follows⟩ := follow r member
  obtain ⟨v, found', activation⟩ := marks.2.2 _ w found
  exact ⟨v, found', fun far => follows (activation ▸ far)⟩


/-- With unique records, a validator's first record in a sublist is its record in the list. -/
private theorem find?_of_sublist {xs ys : List AttesterRecord}
    (unique : (ys.map (·.validatorIndex)).Nodup) (sub : xs.Sublist ys)
    {index : ValidatorIndex} {r : AttesterRecord}
    (found : xs.find? (·.validatorIndex == index) = some r) :
    ys.find? (·.validatorIndex == index) = some r := by
  have named : r.validatorIndex = index := by simpa using List.find?_some found
  subst named
  exact find?_of_unique unique (sub.subset (List.mem_of_find?_eq_some found))

/-- A filter that a computation runs is the plain filter of its test's results. -/
private theorem filterAuxM_eq_filter {ε α : Type} {test : α → Except ε Bool} :
    ∀ {list kept out : List α}, List.filterAuxM test list kept = .ok out →
      out = (list.filter fun x => match test x with | .ok b => b | .error _ => false).reverse ++
        kept
  | [], kept, out, computed => by
    simp only [Toolchain.List.filterAuxM_nil, pure, Except.pure, Except.ok.injEq] at computed
    simp [computed]
  | first :: rest, kept, out, computed => by
    simp only [Toolchain.List.filterAuxM_cons, bind_ok_iff] at computed
    obtain ⟨chosen, chosenOk, computed⟩ := computed
    rw [filterAuxM_eq_filter computed, List.filter_cons, chosenOk]
    cases chosen <;> simp

/-- A filter that a computation runs is the plain filter of its test's results. -/
private theorem filterM_eq_filter {ε α : Type} {test : α → Except ε Bool} {list out : List α}
    (computed : list.filterM test = .ok out) :
    out = list.filter fun x => match test x with | .ok b => b | .error _ => false := by
  simp only [Toolchain.List.filterM_eq, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨reversed, filtered, rfl⟩ := computed
  rw [filterAuxM_eq_filter filtered]
  simp

/-- The prune keeps a first record that covers an epoch from the previous one, at a live validator.

Such a record ends after the previous epoch, so it passes the prune. -/
theorem prune_recordAt_of {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (pruned : pruneAttesterRecords s pq = .ok t)
    {epoch : Epoch} (low : getPreviousEpoch s ≤ epoch) {index : ValidatorIndex} {v : Validator}
    (read : s.validators.data[index.toNat]? = some v) (active : epoch < v.exitEpoch)
    (held : RecordAt s pq index epoch) : RecordAt t pq index epoch := by
  obtain ⟨r, found, covers⟩ := held
  have named : r.validatorIndex = index := by simpa using List.find?_some found
  unfold pruneAttesterRecords at pruned
  obtain ⟨kept, filtered, rest⟩ := bind_ok_iff.mp pruned
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  have listed := Array.toList_filterM (xs := (s.attesterRecords pq).data)
    (p := fun record : AttesterRecord =>
      (if record.attesterExitEpoch ≤ getPreviousEpoch s then pure false else do
        let validator ← getValidator s record.validatorIndex
        pure (decide (getPreviousEpoch s < validator.exitEpoch)) : Except AccessorError Bool))
  have ok := listed.symm
  simp only [filtered] at ok
  have filterEq := filterM_eq_filter ok
  -- The record passes the test.
  have passes : (if r.attesterExitEpoch ≤ getPreviousEpoch s then pure false else do
      let validator ← getValidator s r.validatorIndex
      pure (decide (getPreviousEpoch s < validator.exitEpoch)) : Except AccessorError Bool) =
      .ok true := by
    have late : ¬ r.attesterExitEpoch ≤ getPreviousEpoch s := fun ended =>
      absurd (UInt64.le_trans ended low) (UInt64.not_le.mpr covers.2)
    rw [ite_eq_right late, named]
    simp [getValidator, read, bind, Except.bind, pure, Except.pure,
      UInt64.lt_of_le_of_lt low active]
  refine ⟨r, ?_, covers⟩
  change (Array.toList kept).find? _ = _
  rw [filterEq, List.find?_filter]
  obtain ⟨hit, j, hj, at_j, before⟩ := List.find?_eq_some_iff_getElem.mp found
  refine List.find?_eq_some_iff_getElem.mpr ⟨?_, j, hj, at_j, fun n hn => ?_⟩
  · simp only [decide_eq_true_eq]
    exact ⟨by rw [passes], hit⟩
  · have miss := before n hn
    simp only [records, Bool.not_eq_true', beq_eq_false_iff_ne] at miss
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, beq_iff_eq]
    exact fun _ => miss

/-- With unique records, the prune keeps the first record of a validator active after the epoch.

That holds at each epoch from the previous one, since a record that covers it passes the prune. -/
theorem prune_recordAt {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (unique : s.AttesterRecordsUnique) (pruned : pruneAttesterRecords s pq = .ok t)
    {epoch : Epoch} (low : getPreviousEpoch s ≤ epoch) {index : ValidatorIndex} {v : Validator}
    (read : s.validators.data[index.toNat]? = some v) (active : epoch < v.exitEpoch) :
    RecordAt t pq index epoch ↔ RecordAt s pq index epoch := by
  obtain ⟨sub, -, -, -, -⟩ := pruneAttesterRecords_records pruned
  have uniqueT : ((records t pq).map (·.validatorIndex)).Nodup :=
    (sub.map _).nodup (unique pq)
  constructor
  · rintro ⟨r, found, covers⟩
    exact ⟨r, find?_of_sublist (unique pq) sub found, covers⟩
  · rintro ⟨r, found, covers⟩
    have named : r.validatorIndex = index := by simpa using List.find?_some found
    -- The record ends after the previous epoch, at a validator that exits after it.
    unfold pruneAttesterRecords at pruned
    obtain ⟨kept, filtered, rest⟩ := bind_ok_iff.mp pruned
    simp only [pure, Except.pure, Except.ok.injEq] at rest
    subst rest
    have listed := Array.toList_filterM (xs := (s.attesterRecords pq).data)
      (p := fun record : AttesterRecord =>
        (if record.attesterExitEpoch ≤ getPreviousEpoch s then pure false else do
          let validator ← getValidator s record.validatorIndex
          pure (decide (getPreviousEpoch s < validator.exitEpoch)) : Except AccessorError Bool))
    have ok := listed.symm
    simp only [filtered] at ok
    have member : r ∈ records { s with attesterRecords := fun _ => ⟨kept⟩ } pq := by
      refine mem_filterM_ok_of_test ok (List.mem_of_find?_eq_some found) ?_
      have late : ¬ r.attesterExitEpoch ≤ getPreviousEpoch s := fun ended =>
        absurd (UInt64.le_trans ended low) (UInt64.not_le.mpr covers.2)
      rw [ite_eq_right late, named]
      simp [getValidator, read, bind, Except.bind, pure, Except.pure,
        UInt64.lt_of_le_of_lt low active]
    refine ⟨r, ?_, covers⟩
    rw [← named]
    exact find?_of_unique uniqueT member


/-- Marks keep each validator's first record. -/
theorem Marks.recordAt {s t : BeaconState preset fork} {pq : .pq ≤ fork} (marks : Marks s t)
    {index : ValidatorIndex} {epoch : Epoch} :
    RecordAt t pq index epoch ↔ RecordAt s pq index epoch := by
  have same : records t pq = records s pq := by simp [records, marks.1]
  simp only [RecordAt, same]

/-- From PQ, the registry updates keep the records, the slot and the activation epochs.

From PQ the registry stage is the pass over the validators alone. -/
theorem registry_marks (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (computed : processRegistryUpdates config s = .ok t) : Marks s t :=
  foldlM_ok_invariant (Marks s) (fun _ _ _ held step =>
    held.trans (marks_updateRegistryEntryElectra pq step)) (.refl _)
    (processRegistryUpdates_ok_of_pq pq computed)

/-- From PQ, the seat pass keeps each validator's first record of the state after its prune.

That holds at each epoch up to the fixed epoch. -/
theorem seatPass_recordAt {pq : .pq ≤ fork} {s pruned seated t : BeaconState preset fork}
    (follow : RecordsFollowActivation s pq) {epoch : Epoch}
    (fixed : epoch.toNat ≤ (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (far : epoch < FAR_FUTURE_EPOCH) (prunedOk : pruneAttesterRecords s pq = .ok pruned)
    (seatedOk : processSeatUpdates config pruned pq = .ok seated)
    (exited : exitUnseatedEntrants config seated pq = .ok t) :
    t.slot = s.slot ∧ ∀ index, RecordAt t pq index epoch ↔ RecordAt pruned pq index epoch := by
  obtain ⟨sub, -, -, prunedSlot, prunedValidators⟩ := pruneAttesterRecords_records prunedOk
  have followPruned : RecordsFollowActivation pruned pq := fun r member => by
    rw [prunedValidators]
    exact follow r (sub.subset member)
  have exits := marks_exitUnseatedEntrants exited
  have epochOf : getCurrentEpoch pruned = getCurrentEpoch s := by
    simp only [getCurrentEpoch, prunedSlot]
  obtain ⟨seatedSlot, agree⟩ := agree_processSeatUpdates (by rw [epochOf]; exact fixed) far
    followPruned seatedOk
  exact ⟨exits.2.1.trans (seatedSlot.trans prunedSlot),
    fun index => exits.recordAt.trans (agree.covers_iff index).symm⟩


/-! ## The pending deposits -/

/-- A new validator writes no record and keeps the slot. -/
theorem addValidatorToRegistry_records {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey withdrawalCredentials amount = .ok t) :
    t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure,
      Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    exact ⟨rfl, rfl⟩
  · split at computed
    · cases computed
      exact ⟨rfl, rfl⟩
    · cases computed

/-- A step that keeps the slot.

From a state whose fixed epoch bounds an epoch, it also keeps the agreement at that epoch. -/
def PendingStep (pq : .pq ≤ fork) (epoch : Epoch) (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧
    (epoch.toNat ≤ (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat →
      Agree epoch (records s pq) (records t pq))

theorem PendingStep.refl {pq : .pq ≤ fork} {epoch : Epoch} (s : BeaconState preset fork) :
    PendingStep pq epoch s s :=
  ⟨rfl, fun _ => .refl _ _⟩

theorem PendingStep.trans {pq : .pq ≤ fork} {epoch : Epoch} {s m t : BeaconState preset fork}
    (one : PendingStep pq epoch s m) (two : PendingStep pq epoch m t) :
    PendingStep pq epoch s t := by
  refine ⟨two.1.trans one.1, fun fixed => (one.2 fixed).trans (two.2 ?_)⟩
  simpa only [getCurrentEpoch, one.1] using fixed

/-- A step that keeps the records and the slot is a pending step. -/
theorem PendingStep.of_eq {pq : .pq ≤ fork} {epoch : Epoch} {s t : BeaconState preset fork}
    (records' : t.attesterRecords = s.attesterRecords) (slot : t.slot = s.slot) :
    PendingStep pq epoch s t := by
  have same : records t pq = records s pq := by simp [records, records']
  exact ⟨slot, fun _ => same ▸ .refl _ _⟩

/-- A pending deposit is a pending step.

It writes no record: it raises a balance, or adds a validator that it may register. -/
theorem pendingStep_applyPendingDeposit {pq : .pq ≤ fork} {epoch : Epoch}
    {s t : BeaconState preset fork} {d : PendingDeposit}
    (run : applyPendingDeposit config checks s d = .ok t) : PendingStep pq epoch s t := by
  rcases applyPendingDeposit_cases run with rfl | ⟨_, raised⟩ | ⟨-, added, add, rfl | registered⟩
  · exact .refl _
  · obtain ⟨_, set⟩ := increaseBalance_ok raised
    obtain ⟨_, rfl⟩ := setBalance_ok set
    exact .of_eq rfl rfl
  · obtain ⟨addRecords, addSlot⟩ := addValidatorToRegistry_records add
    exact .of_eq addRecords addSlot
  · obtain ⟨_, _, _, rfl⟩ := registered
    obtain ⟨addRecords, addSlot⟩ := addValidatorToRegistry_records add
    exact .of_eq addRecords addSlot

/-- From PQ, the pending deposits of an epoch keep the slot.

They also keep the agreement at an epoch up to the fixed epoch. -/
theorem pendingDeposits_agree (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {epoch : Epoch} (_far : epoch < FAR_FUTURE_EPOCH)
    (computed : processPendingDepositsAtFork config checks s electra = .ok t) :
    PendingStep pq epoch s t := by
  unfold processPendingDepositsAtFork at computed
  exact processPendingDeposits_of (PendingStep pq epoch) PendingStep.refl
    (fun one two => one.trans two) (fun ok => pendingStep_applyPendingDeposit ok)
    (fun _ _ _ => .of_eq rfl rfl) computed

/-! ## The other stages write no record -/

/-- A pass over the pending consolidations writes no record and keeps the slot. -/
theorem passPendingConsolidations_records {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {s : BeaconState preset fork} {result},
      passPendingConsolidations nextEpoch s consolidations = .ok result →
      result.1.attesterRecords = s.attesterRecords ∧ result.1.slot = s.slot
  | [], s, result, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl⟩
  | consolidation :: rest, s, result, computed => by
    simp only [passPendingConsolidations] at computed
    obtain ⟨source, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · obtain ⟨⟨u, read⟩, passed, done⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at done
      subst done
      exact passPendingConsolidations_records (result := (u, read)) passed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨rfl, rfl⟩
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨lowered, lowerOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨raised, raiseOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, set⟩ := decreaseBalance_ok (liftAccessor_ok.mp lowerOk)
    obtain ⟨_, rfl⟩ := setBalance_ok set
    obtain ⟨_, set⟩ := increaseBalance_ok (liftAccessor_ok.mp raiseOk)
    obtain ⟨_, rfl⟩ := setBalance_ok set
    -- The rest of the pass, from a state with the records and the slot of the state before.
    have finish {frozen : BeaconState preset fork}
        (kept : frozen.attesterRecords = s.attesterRecords ∧ frozen.slot = s.slot)
        (computed : (do
          let x ← passPendingConsolidations nextEpoch frozen rest
          pure (x.fst, x.snd + 1) : Except TransitionError _) = .ok result) :
        result.1.attesterRecords = s.attesterRecords ∧ result.1.slot = s.slot := by
      obtain ⟨⟨u, read⟩, passed, done⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at done
      subst done
      obtain ⟨records', slot⟩ := passPendingConsolidations_records (result := (u, read)) passed
      exact ⟨records'.trans kept.1, slot.trans kept.2⟩
    split at computed
    · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
      refine finish ?_ computed
      have frozenOk := liftAccessor_ok.mp frozenOk
      unfold increaseFrozenEffectiveBalance at frozenOk
      obtain ⟨_, -, frozenOk⟩ := bind_ok_iff.mp frozenOk
      split at frozenOk
      · cases frozenOk; exact ⟨rfl, rfl⟩
      split at frozenOk
      · cases frozenOk; exact ⟨rfl, rfl⟩
      obtain ⟨_, -, set⟩ := bind_ok_iff.mp frozenOk
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact ⟨rfl, rfl⟩
    · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
      cases frozenOk
      refine finish ?_ computed
      exact ⟨rfl, rfl⟩

/-- An epoch stage writes no record, unless it is the registry, the deposits or the seat pass.

It also keeps the slot. -/
theorem EpochStage.Edge.attesterRecords {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits) (seats : stage ≠ .seats := by decide) :
    t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot := by
  by_cases plain : stage ≠ .rewards ∧ stage ≠ .reserveRewards ∧ stage ≠ .slashings ∧
      stage ≠ .pendingConsolidations ∧ stage ≠ .effectiveBalances
  · exact plainEdge edge ⟨plain.1, plain.2.1, other.1, plain.2.2.1, other.2, plain.2.2.2.1,
      plain.2.2.2.2, seats⟩
  cases stage <;> simp only [EpochStage.Edge] at edge
  case rewards =>
    rw [processRewardsAndPenalties_frame edge]
    exact ⟨rfl, rfl⟩
  case reserveRewards =>
    split at edge
    · exact processReserveRewards_rel
        (fun a b : BeaconState preset fork =>
          b.attesterRecords = a.attesterRecords ∧ b.slot = a.slot)
        (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
        (fun raised => by
          obtain ⟨_, set⟩ := increaseBalance_ok raised
          obtain ⟨_, rfl⟩ := setBalance_ok set
          exact ⟨rfl, rfl⟩) edge
    · exact edge ▸ ⟨rfl, rfl⟩
  case slashings =>
    rw [processSlashings_frame edge]
    exact ⟨rfl, rfl⟩
  case pendingConsolidations =>
    split at edge
    · simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at edge
      split at edge
      · cases edge
      split at edge
      · cases edge
      rename_i passed
      cases edge
      exact passPendingConsolidations_records passed
    · exact edge ▸ ⟨rfl, rfl⟩
  case effectiveBalances =>
    rw [processEffectiveBalanceUpdates_frame edge]
    exact ⟨rfl, rfl⟩
  all_goals simp at plain
where
  plainEdge {stage : EpochStage} {s t : BeaconState preset fork}
      (edge : EpochStage.Edge config checks stage s t)
      (other : stage ≠ .rewards ∧ stage ≠ .reserveRewards ∧ stage ≠ .registry ∧
        stage ≠ .slashings ∧ stage ≠ .pendingDeposits ∧ stage ≠ .pendingConsolidations ∧
        stage ≠ .effectiveBalances ∧ stage ≠ .seats) :
      t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot := by
    cases stage <;> simp only [EpochStage.Edge] at edge
    case justification =>
      obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
      · exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
        rw [← rest]
        exact ⟨rfl, rfl⟩
    case inactivity =>
      split at edge
      · rw [processInactivityUpdates_frame edge]
        exact ⟨rfl, rfl⟩
      · exact edge ▸ ⟨rfl, rfl⟩
    case eth1Reset =>
      split at edge
      · rw [processEth1DataReset_frame edge]
        exact ⟨rfl, rfl⟩
      · exact edge ▸ ⟨rfl, rfl⟩
    case payments =>
      split at edge
      · rw [processBuilderPendingPayments_eq edge]
        exact ⟨rfl, rfl⟩
      · exact edge ▸ ⟨rfl, rfl⟩
    case slashingsReset =>
      obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
      exact ⟨rfl, rfl⟩
    case randaoReset =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
      exact ⟨rfl, rfl⟩
    case history =>
      split at edge
      · unfold processHistoricalSummariesUpdate at edge
        simp only [bind, Except.bind, pure, Except.pure] at edge
        repeat' (split at edge <;> try cases edge)
        all_goals exact ⟨rfl, rfl⟩
      · unfold processHistoricalRootsUpdate at edge
        simp only [bind_ok_iff, liftAccessor_ok] at edge
        obtain ⟨_, _, edge⟩ := edge
        split at edge
        · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
          obtain ⟨_, _, _, _, rfl⟩ := edge
          exact ⟨rfl, rfl⟩
        · cases edge; exact ⟨rfl, rfl⟩
    case participation =>
      split at edge
      · subst edge
        exact ⟨rfl, rfl⟩
      · rename_i early
        obtain ⟨u, computed, _, _, restored⟩ :=
          processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
        obtain rfl := Except.ok.inj (computed.symm.trans edge)
        exact ⟨congrArg (·.attesterRecords) restored, congrArg (·.slot) restored⟩
    case syncCommittees =>
      split at edge
      · unfold processSyncCommitteeUpdates at edge
        simp only [bind, Except.bind, pure, Except.pure] at edge
        repeat' (split at edge <;> try cases edge)
        all_goals exact ⟨rfl, rfl⟩
      · exact edge ▸ ⟨rfl, rfl⟩
    case proposerLookahead =>
      split at edge
      · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
          Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        exact ⟨rfl, rfl⟩
      · exact edge ▸ ⟨rfl, rfl⟩
    case ptcWindow =>
      split at edge
      · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        exact ⟨rfl, rfl⟩
      · exact edge ▸ ⟨rfl, rfl⟩
    case preregistrationExpiry =>
      split at edge
      · subst edge
        exact ⟨rfl, rfl⟩
      · exact edge ▸ ⟨rfl, rfl⟩
    all_goals simp at other

/-- The stages before the registry updates keep the registry, the records and the slot. -/
theorem EpochStage.Edge.beforeRegistry {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (member : stage ∈ EpochStage.stagesBefore .registry) :
    t.validators = s.validators ∧ t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot := by
  obtain ⟨records', slot⟩ := AttestingKept.EpochStage.Edge.attesterRecords edge
    ⟨by rintro rfl; exact absurd member (by decide), by rintro rfl; exact absurd member (by decide)⟩
    (by rintro rfl; exact absurd member (by decide))
  refine ⟨?_, records', slot⟩
  cases stage <;> try exact absurd member (by decide)
  case justification | inactivity =>
    exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩).1
  case rewards =>
    simp only [EpochStage.Edge] at edge
    rw [processRewardsAndPenalties_frame edge]
  case reserveRewards =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processReserveRewards_rel
        (fun a b : BeaconState preset fork => b.validators = a.validators)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun raised => by
          obtain ⟨_, set⟩ := increaseBalance_ok raised
          obtain ⟨_, rfl⟩ := setBalance_ok set
          rfl) edge
    · exact edge ▸ rfl

/-! ## The stages before the seat pass -/

/-- From PQ, a step before the seat pass keeps the records, the slot and each activation epoch.

It keeps each exit epoch, or assigns one after the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
private def BeforeSeats (s t : BeaconState preset fork) : Prop :=
  t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot ∧
    ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → ∃ w,
      t.validators.data[i]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
        (w.exitEpoch = v.exitEpoch ∨
          (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat)

private theorem BeforeSeats.refl (s : BeaconState preset fork) : BeforeSeats s s :=
  ⟨rfl, rfl, fun _ v found => ⟨v, found, rfl, .inl rfl⟩⟩

private theorem BeforeSeats.trans {s m t : BeaconState preset fork} (one : BeforeSeats s m)
    (two : BeforeSeats m t) : BeforeSeats s t := by
  refine ⟨two.1.trans one.1, two.2.1.trans one.2.1, fun i v found => ?_⟩
  obtain ⟨u, mid, activation, exit⟩ := one.2.2 i v found
  obtain ⟨w, last, activation', exit'⟩ := two.2.2 i u mid
  have epoch : getCurrentEpoch m = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.2.1]
  rw [epoch] at exit'
  refine ⟨w, last, activation'.trans activation, ?_⟩
  rcases exit' with same | late
  · rw [same]
    exact exit
  · exact .inr late

/-- A step that keeps the records, the slot and each validator keeps the rest. -/
private theorem BeforeSeats.of_data {s t : BeaconState preset fork}
    (records' : t.attesterRecords = s.attesterRecords) (slot : t.slot = s.slot)
    (kept : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      t.validators.data[i]? = some v) : BeforeSeats s t :=
  ⟨records', slot, fun i v found => ⟨v, kept i v found, rfl, .inl rfl⟩⟩

/-- A write of a validator that keeps its activation epoch, and its exit epoch or sets it late. -/
private theorem beforeSeats_setValidatorAt {s t : BeaconState preset fork} {position : Nat}
    {old new : Validator} (read : s.validators.data[position]? = some old)
    (set : s.setValidatorAt position new = .ok t)
    (activation : new.activationEpoch = old.activationEpoch)
    (exit : new.exitEpoch = old.exitEpoch ∨
      (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < new.exitEpoch.toNat) :
    BeforeSeats s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, rfl, fun i v found => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  by_cases here : i = position
  · subst here
    rw [read, Option.some.injEq] at found
    subst found
    exact ⟨new, by simp [inside], activation, exit⟩
  · exact ⟨v, by rw [Array.getElem?_set_ne inside (Ne.symm here)]; exact found, rfl, .inl rfl⟩

/-- An exit takes its epoch from the exit queue.

That epoch is after the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
private theorem beforeSeats_initiateValidatorExit {s t : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config s index = .ok t) :
    BeforeSeats s t := by
  obtain ⟨v, found, ⟨-, rfl⟩ | ⟨-, queued, exitEpoch, _, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  -- The exit queue reads the state without the registration, which has the same epoch.
  have late : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < exitEpoch.toNat := by
    have := exitQueue_lt queue
    exact this
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  rw [setValidator_eq_setValidatorAt] at set
  have read : s.validators.data[index.toNat]? = some v := getValidator_eq_ok_iff.mp found
  have step := beforeSeats_setValidatorAt (old := v) (by exact read) set rfl (.inr late)
  exact (BeforeSeats.of_data rfl rfl fun _ _ found => found).trans step

/-- From PQ, a registry entry update sets eligibility or starts an exit. -/
private theorem beforeSeats_updateRegistryEntryElectra (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {activation : Epoch} {position : Nat}
    (computed : updateRegistryEntryElectra config activation s position = .ok t) :
    BeforeSeats s t := by
  unfold updateRegistryEntryElectra at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  have read := getValidatorAt_eq_ok_iff.mp (liftAccessor_ok.mp found)
  dsimp only at computed
  split at computed
  · obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
    exact beforeSeats_setValidatorAt read (liftAccessor_ok.mp set) rfl (.inl rfl)
  split at computed
  · obtain ⟨_, -, exited⟩ := bind_ok_iff.mp computed
    exact beforeSeats_initiateValidatorExit (liftAccessor_ok.mp exited)
  split at computed
  · rename_i early
    exact absurd (of_decide_eq_true (Bool.and_eq_true_iff.mp early).1) (Nat.not_lt_of_le pq)
  · cases computed
    exact .refl _

/-- A pending deposit raises a balance, or appends a validator that it may register. -/
private theorem beforeSeats_applyPendingDeposit {s t : BeaconState preset fork}
    {d : PendingDeposit} (run : applyPendingDeposit config checks s d = .ok t) :
    BeforeSeats s t := by
  rcases applyPendingDeposit_cases run with rfl | ⟨_, raised⟩ | ⟨-, added, add, rfl | registered⟩
  · exact .refl _
  · obtain ⟨_, set⟩ := increaseBalance_ok raised
    obtain ⟨_, rfl⟩ := setBalance_ok set
    exact .of_data rfl rfl fun _ _ found => found
  all_goals
    obtain ⟨addRecords, addSlot⟩ := addValidatorToRegistry_records add
    have pushed := addValidatorToRegistry_validators_eq_push add
  · exact .of_data addRecords addSlot fun i v found => by
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      simpa [pushed, Array.getElem?_push, Nat.ne_of_lt inside] using found
  · obtain ⟨_, _, _, rfl⟩ := registered
    exact .of_data addRecords addSlot fun i v found => by
      change added.validators.data[i]? = some v
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      simpa [pushed, Array.getElem?_push, Nat.ne_of_lt inside] using found

/-- From PQ, each stage before the seat pass is a step before the seat pass. -/
private theorem EpochStage.Edge.beforeSeats (pq : .pq ≤ fork) {stage : EpochStage}
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks stage s t)
    (member : stage ∈ EpochStage.stagesBefore .seats) : BeforeSeats s t := by
  have notSeats : stage ≠ .seats := by rintro rfl; exact absurd member (by decide)
  by_cases registry : stage = .registry
  · subst registry
    simp only [EpochStage.Edge] at edge
    exact foldlM_ok_invariant (BeforeSeats s) (fun _ _ _ held step =>
      held.trans (beforeSeats_updateRegistryEntryElectra pq step)) (.refl _)
      (processRegistryUpdates_ok_of_pq pq edge)
  by_cases deposits : stage = .pendingDeposits
  · subst deposits
    have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
    simp only [EpochStage.Edge, electra, ↓reduceDIte, processPendingDepositsAtFork] at edge
    exact processPendingDeposits_of BeforeSeats BeforeSeats.refl (fun one two => one.trans two)
      (fun ok => beforeSeats_applyPendingDeposit ok)
      (fun _ _ _ => .of_data rfl rfl fun _ _ found => found) edge
  obtain ⟨records', slot⟩ := AttestingKept.EpochStage.Edge.attesterRecords edge
    ⟨registry, deposits⟩ notSeats
  by_cases consolidations : stage = .pendingConsolidations
  · subst consolidations
    simp only [EpochStage.Edge] at edge
    split at edge
    · have kept := (processPendingConsolidations_kept edge).1
      refine ⟨records', slot, fun i v found => ?_⟩
      obtain ⟨w, read, same⟩ := kept.lookup found
      exact ⟨w, read, congrArg (·.activationEpoch) same, .inl (congrArg (·.exitEpoch) same)⟩
    · subst edge
      exact .refl _
  have balances : stage ≠ .effectiveBalances := by rintro rfl; exact absurd member (by decide)
  have validators := edge.validators_eq ⟨registry, deposits, balances, fun _ => consolidations⟩
    (fun _ => notSeats)
  exact .of_data records' slot fun _ _ found => by rw [validators]; exact found

end AttestingKept

/-! ## The epoch transition -/

open AttestingKept EpochStage EpochTrace in
/-- From PQ, the epoch transition keeps each first record of the pruned seat pass input.

That holds at each epoch up to the fixed epoch.

The stages before the seat pass keep the records and the slot.

They keep each validator that exits after the epoch, with its activation epoch.

It still exits after the epoch, since a new exit comes from the exit queue. -/
theorem processEpoch_recordAt (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after)
    (follow : RecordsFollowActivation state pq) {epoch : Epoch}
    (fixed : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (far : epoch < FAR_FUTURE_EPOCH) :
    ∃ m pruned : BeaconState preset fork, m.attesterRecords = state.attesterRecords ∧
      m.slot = state.slot ∧
      (∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v → epoch < v.exitEpoch →
        ∃ w, m.validators.data[i]? = some w ∧ epoch < w.exitEpoch ∧
          w.activationEpoch = v.activationEpoch) ∧
      pruneAttesterRecords m pq = .ok pruned ∧
      ∀ index, RecordAt after pq index epoch ↔ RecordAt pruned pq index epoch := by
  -- The schedule is cut at the seat pass.
  --
  -- Every later stage writes no record.
  have trace := processEpoch_trace computed
  rw [epochStages_eq_cut .seats] at trace
  obtain ⟨m, m₂, head, seatsOk, rest⟩ := EpochTrace.cut.mp trace
  have before := head.transport BeforeSeats BeforeSeats.refl (fun one two => one.trans two)
    (fun _ member _ _ step =>
      AttestingKept.EpochStage.Edge.beforeSeats pq (action_cases.mp step) member)
  have restKept := rest.transport (fun a b : BeaconState preset fork =>
      b.attesterRecords = a.attesterRecords ∧ b.slot = a.slot)
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
    (fun k member _ _ step =>
      AttestingKept.EpochStage.Edge.attesterRecords (action_cases.mp step)
        ⟨by rintro rfl; exact absurd member (by decide),
          by rintro rfl; exact absurd member (by decide)⟩
        (by rintro rfl; exact absurd member (by decide)))
  have epochM : getCurrentEpoch m = getCurrentEpoch state := by
    simp only [getCurrentEpoch, before.2.1]
  -- The records still follow activation at the seat pass.
  have followM : RecordsFollowActivation m pq := fun r member => by
    have same : records m pq = records state pq := by simp [records, before.1]
    rw [same] at member
    obtain ⟨v, found, follows⟩ := follow r member
    obtain ⟨w, read, activation, -⟩ := before.2.2 _ v found
    exact ⟨w, read, fun farW => follows (activation ▸ farW)⟩
  have seats := action_cases.mp seatsOk
  simp only [Edge, pq, ↓reduceDIte] at seats
  obtain ⟨pruned, seated, prunedOk, seatedOk, exited⟩ := seats
  obtain ⟨-, covers⟩ :=
    seatPass_recordAt followM (by rw [epochM]; exact fixed) far prunedOk seatedOk exited
  have same {a b : BeaconState preset fork} (records' : b.attesterRecords = a.attesterRecords)
      (index : ValidatorIndex) :
      RecordAt b pq index epoch ↔ RecordAt a pq index epoch := by
    have : records b pq = records a pq := by simp [records, records']
    simp only [RecordAt, this]
  refine ⟨m, pruned, before.1, before.2.1, fun i v found live => ?_, prunedOk,
    fun index => (same restKept.1 index).trans (covers index)⟩
  -- An exit epoch that a stage assigned is after the fixed epoch.
  obtain ⟨w, read, activation, exit⟩ := before.2.2 i v found
  refine ⟨w, read, ?_, activation⟩
  rcases exit with kept | late
  · rw [kept]
    exact live
  · exact UInt64.lt_iff_toNat_lt.mpr (by omega)

/-- The facts that an active validator gives about an epoch up to the fixed epoch. -/
private theorem active_facts {epoch : Epoch} {v : Validator}
    (activeV : isActiveValidator v epoch = true) (fixed : epoch ≤ activityFixedEpoch state) :
    epoch < v.exitEpoch ∧ epoch < FAR_FUTURE_EPOCH ∧
      epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeV
  refine ⟨activeV.2, UInt64.lt_of_lt_of_le activeV.2 (UInt64.le_iff_toNat_le.mpr (by
      have := v.exitEpoch.toNat_lt_size
      simp only [UInt64.size] at this
      change _ ≤ 2 ^ 64 - 1
      omega)), ?_⟩
  have := UInt64.le_iff_toNat_le.mp fixed
  rw [activityFixedEpoch_toNat] at this
  omega

open AttestingKept in
/-- From PQ, the epoch transition keeps who attests at each epoch.

The epochs are those from the previous one up to the fixed epoch of activity.

The records must name each validator at most once.

Otherwise the prune could uncover a second record.

The records must also follow activation.

Otherwise a stale record of an entrant could end a holder's record early. -/
theorem processEpoch_attesting (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after)
    (unique : state.AttesterRecordsUnique) (follow : RecordsFollowActivation state pq)
    {epoch : Epoch}
    (low : (getCurrentEpoch state).toNat ≤ epoch.toNat + 1)
    (fixed : epoch ≤ activityFixedEpoch state) (index : ValidatorIndex) :
    isAttestingValidator after pq index epoch = isAttestingValidator state pq index epoch := by
  have active := activeKept_processEpoch computed epoch fixed index.toNat
  apply Bool.eq_iff_iff.mpr
  rw [isAttestingValidator_iff, isAttestingValidator_iff, active]
  -- An inactive validator attests on neither side.
  by_cases act : isActiveAt state epoch index.toNat = true
  case neg => simp [act]
  simp only [act, and_true]
  obtain ⟨v, read, activeV⟩ := isActiveAt_eq_true_iff.mp act
  obtain ⟨exits, far, fixedNat⟩ := active_facts activeV fixed
  obtain ⟨m, pruned, records', slot, kept, prunedOk, covers⟩ :=
    processEpoch_recordAt pq computed follow fixedNat far
  obtain ⟨w, readM, exitsM, -⟩ := kept _ v read exits
  have recordsM : records m pq = records state pq := by simp [records, records']
  refine (covers index).trans ((prune_recordAt (fun pq' => ?_) prunedOk ?_
    readM exitsM).trans ?_)
  · simpa [getAttesterIndices, records'] using unique pq'
  · apply UInt64.le_iff_toNat_le.mpr
    rw [getPreviousEpoch_toNat, show getCurrentEpoch m = getCurrentEpoch state by
      simp only [getCurrentEpoch, slot]]
    omega
  · simp only [RecordAt, recordsM]

open AttestingKept in
/-- From PQ, a validator that attests at an epoch still attests at it after the epoch transition.

The epoch is from the previous one up to the fixed epoch.

Unlike the equality, it needs no uniqueness of the records. -/
theorem processEpoch_attesting_of (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after)
    (follow : RecordsFollowActivation state pq) {epoch : Epoch}
    (low : (getCurrentEpoch state).toNat ≤ epoch.toNat + 1)
    (fixed : epoch ≤ activityFixedEpoch state) {index : ValidatorIndex}
    (attesting : isAttestingValidator state pq index epoch = true) :
    isAttestingValidator after pq index epoch = true := by
  have active := activeKept_processEpoch computed epoch fixed index.toNat
  rw [isAttestingValidator_iff] at attesting ⊢
  rw [active]
  refine ⟨?_, attesting.2⟩
  obtain ⟨v, read, activeV⟩ := isActiveAt_eq_true_iff.mp attesting.2
  obtain ⟨exits, far, fixedNat⟩ := active_facts activeV fixed
  obtain ⟨m, pruned, records', slot, kept, prunedOk, covers⟩ :=
    processEpoch_recordAt pq computed follow fixedNat far
  obtain ⟨w, readM, exitsM, -⟩ := kept _ v read exits
  have recordsM : records m pq = records state pq := by simp [records, records']
  refine (covers index).mpr (prune_recordAt_of prunedOk ?_ readM exitsM ?_)
  · apply UInt64.le_iff_toNat_le.mpr
    rw [getPreviousEpoch_toNat, show getCurrentEpoch m = getCurrentEpoch state by
      simp only [getCurrentEpoch, slot]]
    omega
  · simp only [RecordAt, recordsM]
    exact attesting.1

end EthLib.Consensus
