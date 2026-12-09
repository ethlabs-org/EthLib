module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
public import EthLib.Consensus.Proofs.Transition.AttesterRecords
import EthLib.Consensus.Proofs.Transition.AttesterRecordsEpoch
import EthLib.Consensus.Proofs.Transition.AttesterRecordsWellFormed
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# The finite exits of first attester records

From PQ the first attester record of a validator gains a finite exit epoch only in a handover.

`replaceAttestingValidator` is the only writer of an exit epoch.

A record that a step appends holds a seat and joins after the current epoch.

So no handover in the same step replaces it, as a replaced holder attests at that epoch.

The prune only drops records, and with unique records it exposes no other one.

So a run charges a handover for each finite exit of a first record at a PQ state.
-/

namespace EthLib.Consensus.DirectSafety

open Base AttesterRecords

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Lists of records -/

/-- Each first record of `l` is a seat after `e`, or its record in `l0` has its exit or a seat. -/
private def Traced (e : Epoch) (l0 l : List AttesterRecord) : Prop :=
  ∀ v r, l.find? (·.validatorIndex == v) = some r →
    (r.attesterExitEpoch = FAR_FUTURE_EPOCH ∧ e < r.attesterActivationEpoch) ∨
    ∃ old, l0.find? (·.validatorIndex == v) = some old ∧
      (old.attesterExitEpoch = r.attesterExitEpoch ∨ old.attesterExitEpoch = FAR_FUTURE_EPOCH)

/-- A validator with a first record in `l`, whose first record in `l0` holds a seat. -/
private def Handed (l0 l : List AttesterRecord) (d : ValidatorIndex) : Prop :=
  (l.find? (·.validatorIndex == d)).isSome ∧
    ∃ old, l0.find? (·.validatorIndex == d) = some old ∧
      old.attesterExitEpoch = FAR_FUTURE_EPOCH

private theorem Traced.refl (e : Epoch) (l : List AttesterRecord) : Traced e l l :=
  fun _ r found => .inr ⟨r, found, .inl rfl⟩

/-- An appended record leaves each first record that was already there. -/
private theorem find?_append_of_some {l : List AttesterRecord} {x : AttesterRecord}
    {v : ValidatorIndex} {r : AttesterRecord} (found : l.find? (·.validatorIndex == v) = some r) :
    (l ++ [x]).find? (·.validatorIndex == v) = some r := by
  rw [List.find?_append, found]
  rfl

/-- A first record after an append is the old first record, or the appended one. -/
private theorem find?_append_cases {l : List AttesterRecord} {x : AttesterRecord}
    {v : ValidatorIndex} {r : AttesterRecord}
    (found : (l ++ [x]).find? (·.validatorIndex == v) = some r) :
    l.find? (·.validatorIndex == v) = some r ∨ r = x := by
  rw [List.find?_append] at found
  cases old : l.find? (·.validatorIndex == v) with
  | some y =>
    rw [old] at found
    exact .inl found
  | none =>
    rw [old] at found
    simp only [Option.none_or, List.find?_cons, List.find?_nil] at found
    split at found
    · exact .inr (Option.some.inj found).symm
    · cases found

/-- An appended seat that joins after `e` keeps the trace. -/
private theorem Traced.append {e : Epoch} {l0 l : List AttesterRecord} {x : AttesterRecord}
    (traced : Traced e l0 l) (seat : x.attesterExitEpoch = FAR_FUTURE_EPOCH)
    (late : e < x.attesterActivationEpoch) : Traced e l0 (l ++ [x]) := by
  intro v r found
  rcases find?_append_cases found with old | rfl
  · exact traced v r old
  · exact .inl ⟨seat, late⟩

private theorem Handed.append {l0 l : List AttesterRecord} {x : AttesterRecord}
    {d : ValidatorIndex} (handed : Handed l0 l d) : Handed l0 (l ++ [x]) d := by
  obtain ⟨some, rest⟩ := handed
  obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp some
  exact ⟨by rw [find?_append_of_some found]; rfl, rest⟩

/-- A write at the first position of `d` changes only the first record of `d`. -/
private theorem find?_modify {f : AttesterRecord → AttesterRecord}
    (keeps : ∀ r, (f r).validatorIndex = r.validatorIndex) {d : ValidatorIndex} :
    ∀ {l : List AttesterRecord} {p : Nat}, l.findIdx? (·.validatorIndex == d) = some p →
      (l.modify p f).find? (·.validatorIndex == d) = (l.find? (·.validatorIndex == d)).map f ∧
      ∀ v, v ≠ d → (l.modify p f).find? (·.validatorIndex == v) =
        l.find? (·.validatorIndex == v)
  | [], _, found => by simp at found
  | a :: l, p, found => by
    rw [List.findIdx?_cons] at found
    by_cases at_ : a.validatorIndex = d
    · simp only [at_, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at found
      subst found
      refine ⟨by simp [keeps, at_], fun v other => ?_⟩
      have miss : (a.validatorIndex == v) = false := by
        rw [at_]; exact beq_false_of_ne (Ne.symm other)
      simp [keeps, miss]
    · have miss : (a.validatorIndex == d) = false := beq_false_of_ne at_
      simp only [miss, Bool.false_eq_true, ↓reduceIte] at found
      obtain ⟨q, rest, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨here, others⟩ := find?_modify keeps rest
      rw [List.modify_succ_cons]
      refine ⟨by simp only [List.find?_cons, miss, here], fun v other => ?_⟩
      simp only [List.find?_cons, others v other]

/-- A write of the first record of a handed validator keeps the trace and every handed one. -/
private theorem Traced.modify {e : Epoch} {l0 l : List AttesterRecord}
    {f : AttesterRecord → AttesterRecord} (keeps : ∀ r, (f r).validatorIndex = r.validatorIndex)
    {d : ValidatorIndex} {p : Nat} (position : l.findIdx? (·.validatorIndex == d) = some p)
    (traced : Traced e l0 l) (handed : Handed l0 l d) :
    Traced e l0 (l.modify p f) ∧ ∀ d', Handed l0 l d' → Handed l0 (l.modify p f) d' := by
  obtain ⟨here, others⟩ := find?_modify keeps position
  refine ⟨fun v r found => ?_, fun d' handed' => ?_⟩
  · by_cases same : v = d
    · subst same
      obtain ⟨-, old, oldFound, seat⟩ := handed
      exact .inr ⟨old, oldFound, .inr seat⟩
    · rw [others v same] at found
      exact traced v r found
  · by_cases same : d' = d
    · subst same
      refine ⟨?_, handed'.2⟩
      rw [here, Option.isSome_map]
      exact handed'.1
    · exact ⟨by rw [others d' same]; exact handed'.1, handed'.2⟩

/-- A sublist of unique records is traced from them. -/
private theorem Traced.of_sublist {e : Epoch} {l0 l : List AttesterRecord}
    (unique : Unique l0) (sub : l.Sublist l0) : Traced e l0 l := by
  intro v r found
  have same : r.validatorIndex = v := by simpa using List.find?_some found
  have member := sub.subset (List.mem_of_find?_eq_some found)
  refine .inr ⟨r, ?_, .inl rfl⟩
  rw [← same]
  exact find?_of_unique unique member

/-- A seat that joined by `e` is handed: its first record at the start holds a seat. -/
private theorem Handed.of_seated {e : Epoch} {l0 l : List AttesterRecord} {d : ValidatorIndex}
    {r : AttesterRecord} (traced : Traced e l0 l)
    (found : l.find? (·.validatorIndex == d) = some r)
    (seat : r.attesterExitEpoch = FAR_FUTURE_EPOCH) (joined : r.attesterActivationEpoch ≤ e) :
    Handed l0 l d := by
  refine ⟨by rw [found]; rfl, ?_⟩
  rcases traced d r found with ⟨-, late⟩ | ⟨old, oldFound, same | seat'⟩
  · exact absurd joined (UInt64.not_le.mpr late)
  · exact ⟨old, oldFound, same.trans seat⟩
  · exact ⟨old, oldFound, seat'⟩

/-! ## The stages of an epoch -/

section
variable {fork : Base.Fork}

private theorem getAttesterRecord?_eq_find? (s : BeaconState preset fork) (pq : .pq ≤ fork)
    (v : ValidatorIndex) :
    getAttesterRecord? s pq v = (records s pq).find? (·.validatorIndex == v) := by
  unfold getAttesterRecord? records
  rw [Array.find?_toList]

/-- A state at epoch `e` whose records are traced from `l0`. -/
private def StageTraced (pq : .pq ≤ fork) (e : Epoch) (l0 : List AttesterRecord)
    (s : BeaconState preset fork) : Prop :=
  getCurrentEpoch s = e ∧ Traced e l0 (records s pq)

private theorem StageTraced.of_same {pq : .pq ≤ fork} {e : Epoch} {l0 : List AttesterRecord}
    {s t : BeaconState preset fork} (same : t.attesterRecords = s.attesterRecords)
    (slot : t.slot = s.slot) (held : StageTraced pq e l0 s) : StageTraced pq e l0 t := by
  refine ⟨by simp only [getCurrentEpoch, slot]; exact held.1, ?_⟩
  have list : records t pq = records s pq := by simp [records, same]
  rw [list]
  exact held.2

/-- A move appends a seat that joins after the current epoch. -/
private theorem StageTraced.move {pq : .pq ≤ fork} {e : Epoch} {l0 : List AttesterRecord}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei} {b : Epoch}
    (moved : moveToAttestingSet config s pq index balance = .ok (t, b))
    (held : StageTraced pq e l0 s) :
    StageTraced pq e l0 t ∧ ∀ d, Handed l0 (records s pq) d → Handed l0 (records t pq) d := by
  obtain ⟨appended, -, -, late, slot⟩ := moveToAttestingSet_records moved
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  refine ⟨⟨epoch.trans held.1, ?_⟩, fun d handed => appended ▸ handed.append⟩
  rw [appended]
  refine held.2.append rfl ?_
  rw [UInt64.lt_iff_toNat_lt, ← held.1]
  dsimp only
  omega

/-- PQ `replace_attesting_validator` appends a seat at a booking `b` after the epoch.

It then writes the first record of the replaced validator in place. -/
private theorem replaceAttestingValidator_shape {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {replaced index : ValidatorIndex} {balance : Gwei}
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    ∃ (b : Epoch) (p : Nat) (f : AttesterRecord → AttesterRecord),
      (records s pq ++ [AttesterRecord.mk index b FAR_FUTURE_EPOCH]).findIdx?
        (·.validatorIndex == replaced) = some p ∧
      records t pq = (records s pq ++ [AttesterRecord.mk index b FAR_FUTURE_EPOCH]).modify p f ∧
      (∀ r, (f r).validatorIndex = r.validatorIndex) ∧
      (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ b.toNat ∧
      t.slot = s.slot := by
  unfold replaceAttestingValidator at replace
  obtain ⟨⟨m, b⟩, moved, rest⟩ := bind_ok_iff.mp replace
  obtain ⟨appended, -, -, first, slot⟩ := moveToAttestingSet_records moved
  simp only at rest
  split at rest
  · rename_i entering _
    split at rest
    · rename_i p position
      simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      refine ⟨b, p, fun record =>
        { record with attesterExitEpoch := entering.attesterActivationEpoch }, ?_, ?_,
        fun r => rfl, first, slot⟩
      · rw [← appended]
        unfold records
        rcases held : (m.attesterRecords pq).data with ⟨l⟩
        rw [held] at position
        simpa using position
      · change (Array.modify (m.attesterRecords pq).data p _).toList = _
        rw [Array.toList_modify, ← appended]
        rfl
    · cases rest
  · cases rest

/-- A replacement of a handed validator keeps the trace and every handed validator. -/
private theorem StageTraced.replace {pq : .pq ≤ fork} {e : Epoch} {l0 : List AttesterRecord}
    {s t : BeaconState preset fork} {replaced index : ValidatorIndex} {balance : Gwei}
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t)
    (held : StageTraced pq e l0 s) (handed : Handed l0 (records s pq) replaced) :
    StageTraced pq e l0 t ∧ ∀ d, Handed l0 (records s pq) d → Handed l0 (records t pq) d := by
  obtain ⟨b, p, f, position, written, keeps, late, slot⟩ :=
    replaceAttestingValidator_shape replace
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  have appended := held.2.append (x := ⟨index, b, FAR_FUTURE_EPOCH⟩) rfl (by
    rw [UInt64.lt_iff_toNat_lt, ← held.1]
    dsimp only
    omega)
  obtain ⟨traced, kept⟩ := Traced.modify keeps position appended handed.append
  exact ⟨⟨epoch.trans held.1, written ▸ traced⟩, fun d h => written ▸ kept d h.append⟩

/-- A holder with a seat that attests at the current epoch is handed. -/
private theorem handed_of_attesting {pq : .pq ≤ fork} {e : Epoch} {l0 : List AttesterRecord}
    {s : BeaconState preset fork} {d : ValidatorIndex} (held : StageTraced pq e l0 s)
    (seated : hasSeat s pq d = true)
    (attesting : isAttestingValidator s pq d (getCurrentEpoch s) = true) :
    Handed l0 (records s pq) d := by
  obtain ⟨record, -, found, -, -, joined, -⟩ := (isAttestingValidator_eq_true_iff pq).mp attesting
  unfold hasSeat at seated
  rw [found] at seated
  split at seated
  · rename_i same _
    cases same
    simp only [Bool.and_eq_true, beq_iff_eq] at seated
    rw [getAttesterRecord?_eq_find?] at found
    exact Handed.of_seated held.2 found seated.1 (held.1 ▸ joined)
  · cases seated

/-- The seat updates keep the trace: each displaced holder attests with a seat. -/
private theorem StageTraced.seatUpdates {pq : .pq ≤ fork} {e : Epoch}
    {l0 : List AttesterRecord} {s t : BeaconState preset fork}
    (ok : processSeatUpdates config s pq = .ok t) (held : StageTraced pq e l0 s) :
    StageTraced pq e l0 t := by
  unfold processSeatUpdates at ok
  obtain ⟨churn, -, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact held
  obtain ⟨outside, outsideOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, movedOk, ok⟩ := bind_ok_iff.mp ok
  -- Each displaced holder has a seat and attests at the current epoch.
  have displaced : ∀ x ∈ outside, Handed l0 (records s pq) x.2 := by
    intro x member
    obtain ⟨holder, inHolders, made⟩ := mem_of_filterMapM_ok outsideOk x member
    obtain ⟨v, -, made⟩ := bind_ok_iff.mp made
    split at made
    · rename_i cond
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at made
      subst made
      simp only [Bool.and_eq_true] at cond
      have seated := (List.mem_filter.mp (List.mem_filter.mp inHolders).1).2
      exact handed_of_attesting held seated cond.2
    · simp [pure, Except.pure] at made
  -- The moves keep the trace and every displaced holder handed.
  have movedHeld : StageTraced pq e l0 moved ∧ ∀ x ∈ outside, Handed l0 (records moved pq) x.2 :=
    foldlM_ok_invariant
      (fun a => StageTraced pq e l0 a ∧ ∀ x ∈ outside, Handed l0 (records a pq) x.2)
      (fun a index a' aHeld step => by
        obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
        obtain ⟨⟨m', b⟩, stepOk, last⟩ := bind_ok_iff.mp step
        simp only [pure, Except.pure, Except.ok.injEq] at last
        subst last
        obtain ⟨traced, kept⟩ := StageTraced.move stepOk aHeld.1
        exact ⟨traced, fun x member => kept _ (aHeld.2 x member)⟩)
      ⟨held, displaced⟩ movedOk
  -- Each replacement is of a displaced holder, which stays handed.
  refine (foldlM_ok_invariant_of_mem
    (fun a => StageTraced pq e l0 a ∧ ∀ x ∈ outside, Handed l0 (records a pq) x.2)
    (fun a pair a' member aHeld step => ?_) movedHeld ok).1
  obtain ⟨_, -, replace⟩ := bind_ok_iff.mp step
  obtain ⟨x, inSorted, same⟩ := List.mem_map.mp (List.of_mem_zip member).2
  rw [List.mem_mergeSort] at inSorted
  obtain ⟨traced, kept⟩ := StageTraced.replace replace aHeld.1 (same ▸ aHeld.2 x inSorted)
  exact ⟨traced, fun y inside => kept _ (aHeld.2 y inside)⟩

/-- The registry updates keep the trace from their input, whose records are unique. -/
private theorem registry_traced {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (unique : Unique (records s pq)) (computed : processRegistryUpdates config s = .ok t) :
    StageTraced pq (getCurrentEpoch s) (records s pq) t := by
  simp only [processRegistryUpdates, pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨pruned, prunedOk, updated, pass, seated, seatedOk, exited⟩ := computed
  obtain ⟨sub, -, -, prunedSlot, -⟩ := pruneAttesterRecords_records prunedOk
  -- With unique records, the prune exposes no other record.
  have pHeld : StageTraced pq (getCurrentEpoch s) (records s pq) pruned :=
    ⟨by simp only [getCurrentEpoch, prunedSlot], Traced.of_sublist unique sub⟩
  have passStep : ActivityStep pruned updated :=
    foldlM_ok_rel ActivityStep ActivityStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_updateRegistryEntryElectra pq ok) pass
  have sHeld := StageTraced.seatUpdates seatedOk
    (StageTraced.of_same passStep.records passStep.slot pHeld)
  have exitStep := ActivityStep.of_exitUnseatedEntrants exited
  exact StageTraced.of_same exitStep.records exitStep.slot sHeld

/-- A replacement of the smallest replaceable holder keeps the trace: that holder attests. -/
private theorem StageTraced.replaceSmallest {pq : .pq ≤ fork} {e : Epoch}
    {l0 : List AttesterRecord} {s t : BeaconState preset fork} {index : ValidatorIndex}
    {balance : Gwei} {won : Bool}
    (ok : replaceSmallestAttestingValidator config s pq index balance = .ok (t, won))
    (held : StageTraced pq e l0 s) : StageTraced pq e l0 t := by
  unfold replaceSmallestAttestingValidator at ok
  obtain ⟨churn, -, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact held
  obtain ⟨replaceable, mapped, ok⟩ := bind_ok_iff.mp ok
  split at ok
  rotate_left
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact held
  rename_i smallest smallestBalance best
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact held
  obtain ⟨t', replace, last⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at last
  obtain ⟨rfl, -⟩ := last
  have inList : (smallest, smallestBalance) ∈ replaceable :=
    (foldl_keep_or_take _ (fun b x => by
      split
      · exact .inl rfl
      · split <;> simp) replaceable none _ best).resolve_left (by simp)
  obtain ⟨holder, member, made⟩ := mapM_ok_mem mapped _ inList
  obtain ⟨_, -, made⟩ := bind_ok_iff.mp made
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at made
  obtain ⟨rfl, -⟩ := made
  -- A replaceable holder has a seat and attests at the current epoch.
  obtain ⟨active, seated, -⟩ := mem_getReplaceableValidatorIndices member
  have attesting := (mem_getActiveValidatorIndices_pq pq).mp active
  exact (held.replace replace (handed_of_attesting held seated attesting)).1

/-- A top-up keeps the trace, with its replacement. -/
private theorem StageTraced.topUp {pq : .pq ≤ fork} {e : Epoch} {l0 : List AttesterRecord}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {amount : Gwei}
    (ok : applyTopUp config s pq index amount = .ok t) (held : StageTraced pq e l0 s) :
    StageTraced pq e l0 t := by
  unfold applyTopUp at ok
  obtain ⟨raised, raisedOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, _, raisedEq⟩ := increaseBalance_eq_ok_iff.mp raisedOk
  have rHeld : StageTraced pq e l0 raised :=
    StageTraced.of_same (by rw [raisedEq]; rfl) (by rw [raisedEq]; rfl) held
  split at ok
  rotate_left
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact rHeld
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨t', won⟩, replaced, last⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at last
  subst last
  exact rHeld.replaceSmallest replaced

/-- A pending deposit keeps the trace: a new validator writes no record. -/
private theorem StageTraced.pendingDeposit {pq : .pq ≤ fork} {e : Epoch}
    {l0 : List AttesterRecord} {s t : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks s pq deposit = .ok t)
    (held : StageTraced pq e l0 s) : StageTraced pq e l0 t := by
  unfold applyPendingDepositPq at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, -, topUp⟩ := computed
    exact held.topUp topUp
  obtain ⟨creates, -, computed⟩ := bind_ok_iff.mp computed
  split at computed
  rotate_left
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact held
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨index, -, added, addedOk, v, -, computed⟩ := computed
  have step := RecordsQuietStep.of_addValidatorToRegistry addedOk
  have aHeld := StageTraced.of_same step.records step.slot held
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact StageTraced.of_same rfl rfl aHeld
  · obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
    obtain ⟨-, rfl⟩ := setValidator_ok (liftAccessor_ok.mp set)
    exact StageTraced.of_same rfl rfl aHeld

/-- From PQ an epoch traces its records from its input, whose records are unique. -/
private theorem processEpoch_traced {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (unique : Unique (records s pq)) (computed : processEpoch config checks s = .ok t) :
    Traced (getCurrentEpoch s) (records s pq) (records t pq) := by
  obtain ⟨before, next, head, step, tail⟩ := processEpoch_cut .registry computed
  have stagesBefore : EpochStage.stagesBefore .registry =
      [.justification, .inactivity, .rewards, .reserveRewards] := rfl
  have headEq : before.attesterRecords = s.attesterRecords ∧ before.slot = s.slot := by
    refine head.transport
      (fun a b => b.attesterRecords = a.attesterRecords ∧ b.slot = a.slot)
      (fun _ => ⟨rfl, rfl⟩)
      (by
        intro a b c one two
        exact ⟨two.1.trans one.1, two.2.trans one.2⟩)
      (fun k member a b ok => ?_)
    have other : (k ≠ .registry ∧ k ≠ .pendingDeposits) ∧ k ≠ .seats := by
      rw [stagesBefore] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> decide
    have quiet := (EpochStage.action_cases.mp ok).quietStep other.1 other.2
    exact ⟨quiet.records, quiet.slot⟩
  have bRecords : records before pq = records s pq := by simp [records, headEq.1]
  have bEpoch : getCurrentEpoch before = getCurrentEpoch s := by
    simp only [getCurrentEpoch, headEq.2]
  have nHeld := registry_traced (bRecords ▸ unique) (EpochStage.action_cases.mp step)
  rw [bRecords, bEpoch] at nHeld
  refine (tail.transport
    (fun a b => StageTraced pq (getCurrentEpoch s) (records s pq) a →
      StageTraced pq (getCurrentEpoch s) (records s pq) b)
    (fun _ h => h) (fun one two h => two (one h)) (fun k member a b ok => ?_) nHeld).2
  have edge := EpochStage.action_cases.mp ok
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
    simp only [EpochStage.Edge, electra, processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
    exact processPendingDeposits_of
      (fun a b => StageTraced pq (getCurrentEpoch s) (records s pq) a →
        StageTraced pq (getCurrentEpoch s) (records s pq) b)
      (fun _ h => h) (fun one two h => two (one h))
      (fun applied h => StageTraced.pendingDeposit applied h)
      (fun _ _ _ h => StageTraced.of_same rfl rfl h) edge
  · have registry : k ≠ .registry := by
      rintro rfl
      exact absurd member (by decide)
    have quiet := edge.quietStep ⟨registry, deposits⟩
    exact StageTraced.of_same quiet.records quiet.slot

/-- From PQ a slot traces its records from its input, whose records are unique. -/
private theorem advanceSlot_traced {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (unique : Unique (records s pq)) (computed : advanceSlot config checks s = .ok t) :
    Traced (getCurrentEpoch s) (records s pq) (records t pq) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cRecords : records run.cached pq = records s pq := by rw [cachedEq]; rfl
  have cEpoch : getCurrentEpoch run.cached = getCurrentEpoch s := by
    simp only [getCurrentEpoch]
    rw [cachedEq]
  change Traced _ _ (records run.epoched pq)
  rcases epochIfLast_cases run.epochedOk with ⟨-, epochOk⟩ | ⟨-, same⟩
  · have traced := processEpoch_traced (cRecords ▸ unique) epochOk
    rwa [cRecords, cEpoch] at traced
  · rw [same, cRecords]
    exact Traced.refl _ _

end

/-! ## The upgrades -/

/-- An upgrade writes only records that hold a seat: only the upgrade to PQ reaches PQ. -/
private theorem seats_of_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    ∀ pq, ∀ r ∈ records post.val.state pq, r.attesterExitEpoch = FAR_FUTURE_EPOCH := by
  intro pq
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    intro r member
    obtain ⟨-, -, each⟩ := computeAttesterRecords_spec (upgradeToPq_attesterRecords upgraded)
    exact (each r (by simpa [records] using member)).2.1
  case pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    first
      | (obtain ⟨_, -, rfl⟩ := computed; exact absurd pq (by dsimp only; decide))
      | cases computed

/-- The upgrades of a slot keep every record holding a seat. -/
private theorem seats_of_processUpgrades {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    (∀ pq : .pq ≤ forked.fork, ∀ r ∈ records forked.state pq,
      r.attesterExitEpoch = FAR_FUTURE_EPOCH) →
    ∀ pq : .pq ≤ after.fork, ∀ r ∈ records after.state pq,
      r.attesterExitEpoch = FAR_FUTURE_EPOCH := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked _ more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    exact fun _ => more next rest (seats_of_upgradeNext nextOk)
  | case2 forked _ =>
    cases computed
    exact id

/-! ## A step and a run -/

/-- A first record that goes from a seat to a finite exit is charged as a handover. -/
private theorem handover_of_seat {u w : ForkedBeaconState preset}
    (step : Step config checks u w) (pqu : .pq ≤ u.fork) (pqw : .pq ≤ w.fork)
    {v : ValidatorIndex} {old r : AttesterRecord}
    (oldFound : getAttesterRecord? u.state pqu v = some old)
    (seat : old.attesterExitEpoch = FAR_FUTURE_EPOCH)
    (found : getAttesterRecord? w.state pqw v = some r)
    (finite : r.attesterExitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ handover ∈ step.handoverCharges, handover.index = v.toNat ∧
      handover.epoch = r.attesterExitEpoch.toNat := by
  unfold Step.handoverCharges
  simp only [pqu, pqw, ↓reduceDIte]
  refine ⟨⟨v.toNat, r.attesterExitEpoch.toNat,
    ((u.state.validators.data[v.toNat]?).map (·.effectiveBalance.toNat)).getD 0⟩,
    List.mem_filterMap.mpr ⟨v, mem_getAttesterIndices_of_getAttesterRecord? oldFound, ?_⟩,
    rfl, rfl⟩
  simp [oldFound, found, seat, finite]

/-- A finite exit of a first record after a step was there before it, or the step charges it. -/
public theorem Step.recordExit_or_handover {u w : ForkedBeaconState preset}
    (step : Step config checks u w)
    (records : ∀ pq : .pq ≤ u.fork, RecordsWellFormed config u.state pq)
    (pqw : .pq ≤ w.fork) (v : ValidatorIndex) (r : AttesterRecord)
    (found : getAttesterRecord? w.state pqw v = some r)
    (finite : r.attesterExitEpoch ≠ FAR_FUTURE_EPOCH) :
    (∃ (pqu : .pq ≤ u.fork) (old : AttesterRecord), getAttesterRecord? u.state pqu v = some old ∧
      old.attesterExitEpoch = r.attesterExitEpoch) ∨
    ∃ handover ∈ step.handoverCharges, handover.index = v.toNat ∧
      handover.epoch = r.attesterExitEpoch.toNat := by
  cases step with
  | block engine signed due ok =>
    -- A block writes no record.
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have same := attesterRecords_processBlock blockRun.processedOk
    refine .inl ⟨pqw, r, ?_, rfl⟩
    unfold getAttesterRecord? at found ⊢
    rw [← same]
    exact found
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    by_cases pqu : .pq ≤ u.fork
    · -- From PQ no upgrade applies, and the slot traces its records.
      cases processUpgrades_eq_of_fork_le upgraded (Nat.le_trans (fork_le_pq _) pqu)
      have traced := advanceSlot_traced (pq := pqu) ((records pqu).unique pqu) advancedOk
      have read := found
      rw [getAttesterRecord?_eq_find?] at read
      rcases traced v r read with ⟨far, -⟩ | ⟨old, oldFound, same | seat⟩
      · exact absurd far finite
      · exact .inl ⟨pqu, old, by rw [getAttesterRecord?_eq_find?]; exact oldFound, same⟩
      · rw [← getAttesterRecord?_eq_find?] at oldFound
        exact .inr (handover_of_seat (.slot ok) pqu pqw oldFound seat found finite)
    · -- The step that crosses into PQ writes only records that hold a seat.
      have seats := seats_of_processUpgrades upgraded (fun pq => absurd pq pqu) pqw
      rw [getAttesterRecord?_eq_find?] at found
      exact absurd (seats r (List.mem_of_find?_eq_some found)) finite

/-- A run from before PQ charges a handover for each finite exit of a first record at PQ. -/
public theorem Run.handover_charge_of_finite {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : x.fork < .pq) (pq : .pq ≤ y.fork)
    (records : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ pq : .pq ≤ u.fork, RecordsWellFormed config u.state pq)
    (v : ValidatorIndex) (r : AttesterRecord) (found : getAttesterRecord? y.state pq v = some r)
    (finite : r.attesterExitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ handover ∈ tail.handoverCharges, handover.index = v.toNat ∧
      handover.epoch = r.attesterExitEpoch.toNat := by
  induction tail generalizing r with
  | nil => exact absurd pq (Nat.not_le_of_lt early)
  | snoc pre step more =>
    rcases Step.recordExit_or_handover step (records step (.last pre step)) pq v r found
      finite with ⟨pqu, old, oldFound, same⟩ | ⟨handover, member, index, epoch⟩
    · obtain ⟨handover, member, index, epoch⟩ :=
        more pqu (fun step' contained => records step' (.earlier contained step)) old oldFound
          (same ▸ finite)
      exact ⟨handover, List.mem_append_left _ member, index, same ▸ epoch⟩
    · exact ⟨handover, List.mem_append_right _ member, index, epoch⟩

end EthLib.Consensus.DirectSafety
