module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
import all EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ActiveTotal
import EthLib.Consensus.Proofs.Transition.AttesterRecordsWellFormed
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.Totality.PqDepositCreditFrame

/-!
# The departure queues across a PQ epoch

From PQ an epoch calls the exit queue for its ejections.

It books the consolidation queue for each seat it fills, in the seat updates and the top-ups.

The other exits it writes are at the current epoch.

Every call reads the churn of the epoch's input state.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base AttestingKept

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Reads of the total active balance -/

/-- The first attester record of a validator, read from the list of records. -/
private theorem getAttesterRecord?_eq_find {f : Fork} (s : BeaconState preset f) (pq : .pq ≤ f)
    (v : ValidatorIndex) :
    getAttesterRecord? s pq v = (records s pq).find? (·.validatorIndex == v) := by
  unfold getAttesterRecord? records
  rw [← Array.find?_toList]

/-- Each validator of the first state keeps its exit and effective balance in the second. -/
private def Keep {f : Fork} (a b : BeaconState preset f) : Prop :=
  ∀ (p : Nat) (v : Validator), a.validators.data[p]? = some v →
    ∃ w, b.validators.data[p]? = some w ∧ w.exitEpoch = v.exitEpoch ∧
      w.effectiveBalance = v.effectiveBalance

private theorem Keep.refl {f : Fork} (a : BeaconState preset f) : Keep a a :=
  fun _ v found => ⟨v, found, rfl, rfl⟩

private theorem Keep.trans {f : Fork} {a b c : BeaconState preset f} (one : Keep a b)
    (two : Keep b c) : Keep a c := fun p v found => by
  obtain ⟨m, middle, exit, effective⟩ := one p v found
  obtain ⟨w, last, exit', effective'⟩ := two p m middle
  exact ⟨w, last, exit'.trans exit, effective'.trans effective⟩

private theorem Keep.of_data {f : Fork} {a b : BeaconState preset f}
    (same : b.validators.data = a.validators.data) : Keep a b :=
  fun _ v found => ⟨v, by rw [same]; exact found, rfl, rfl⟩

/-- Kept validators keep their effective balance at each index of the first registry. -/
private theorem Keep.effectiveAtIndex {f : Fork} {a b : BeaconState preset f} (kept : Keep a b)
    {j : ValidatorIndex} {v : Validator} (found : a.validators.data[j.toNat]? = some v) :
    effectiveAtIndex b j = effectiveAtIndex a j := by
  obtain ⟨w, read, -, same⟩ := kept _ v found
  unfold EthLib.Consensus.effectiveAtIndex
  rw [found, read]
  exact congrArg (Option.getD · 0) (congrArg some same)

/-- From PQ, agreeing records, activity and effective balances give the same total. -/
private theorem total_eq_of_agree {f : Fork} (pq : .pq ≤ f) {a b : BeaconState preset f}
    (slot : b.slot = a.slot) (agree : Agree (getCurrentEpoch a) (records a pq) (records b pq))
    (active : ∀ p, isActiveAt b (getCurrentEpoch a) p = isActiveAt a (getCurrentEpoch a) p)
    (effective : ∀ (p : Nat) (v : Validator), a.validators.data[p]? = some v →
      ∃ w, b.validators.data[p]? = some w ∧ w.effectiveBalance = v.effectiveBalance) :
    getTotalActiveBalance b = getTotalActiveBalance a := by
  refine getTotalActiveBalance_eq_of_attesting pq slot (fun i => ?_) (fun i attesting => ?_)
  · apply Bool.eq_iff_iff.mpr
    rw [isAttestingValidator_iff, isAttestingValidator_iff, active]
    simp only [RecordAt]
    rw [← agree.covers_iff i]
  · obtain ⟨-, active'⟩ := isAttestingValidator_iff.mp attesting
    obtain ⟨v, read, -⟩ := isActiveAt_eq_true_iff.mp active'
    obtain ⟨w, read', same⟩ := effective i.toNat v read
    simp only [balanceAt, read, read', Option.map_some, Option.getD_some, same]

/-- The consolidation churn reads only the total active balance. -/
private theorem consolidationChurn_congr {f : Fork} {a b : BeaconState preset f}
    (total : getTotalActiveBalance b = getTotalActiveBalance a) :
    getConsolidationChurnLimit config b = getConsolidationChurnLimit config a := by
  simp only [getConsolidationChurnLimit, getBalanceChurnLimit, getActivationExitChurnLimit, total]

/-- The exit churn reads only the total active balance. -/
private theorem exitChurn_congr {f : Fork} {a b : BeaconState preset f}
    (total : getTotalActiveBalance b = getTotalActiveBalance a) :
    exitChurnLimit config b = exitChurnLimit config a := by
  simp only [exitChurnLimit, getExitChurnLimit, getActivationExitChurnLimit,
    getBalanceChurnLimit, total]

/-! ## The writes of the seats -/

/-- From PQ, a run of seat writes from `w` to `u` with its consolidation calls.

It keeps the slot, who attests at the epoch, the exits, the effective balances and the exit queue.

Each call reads the churn of `w` and covers the run's handovers against `ref`. -/
private structure SeatRun {f : Fork} (ref : ValidatorIndex → Gwei) (electra : .pectra ≤ f)
    (pq : .pq ≤ f) (w u : BeaconState preset f)
    (calls : List (IndexedDepartureCall preset config)) : Prop where
  slot : u.slot = w.slot
  agree : Agree (getCurrentEpoch w) (records w pq) (records u pq)
  active : ∀ p, isActiveAt u (getCurrentEpoch w) p = isActiveAt w (getCurrentEpoch w) p
  keep : Keep w u
  exitEpoch : u.earliestExitEpoch electra = w.earliestExitEpoch electra
  exitBalance : u.exitBalanceToConsume electra = w.exitBalanceToConsume electra
  trace : DepartureQueueTrace (w.earliestConsolidationEpoch electra)
    (w.consolidationBalanceToConsume electra) (calls.map (·.call))
    (u.earliestConsolidationEpoch electra) (u.consolidationBalanceToConsume electra)
  cover : HandoverCover ref w u calls
  rates : ∀ called ∈ calls, getConsolidationChurnLimit config w = .ok called.call.rate

private theorem SeatRun.refl {f : Fork} (ref : ValidatorIndex → Gwei) (electra : .pectra ≤ f)
    (pq : .pq ≤ f) (w : BeaconState preset f) :
    SeatRun (config := config) ref electra pq w w [] :=
  ⟨rfl, .refl _ _, fun _ => rfl, .refl _, rfl, rfl, .nil _ _,
    .of_records ref fun _ _ _ => rfl, by simp⟩

/-- A run reaches a state with the total active balance of its start. -/
private theorem SeatRun.total {f : Fork} {ref : ValidatorIndex → Gwei} {electra : .pectra ≤ f}
    {pq : .pq ≤ f} {w u : BeaconState preset f}
    {calls : List (IndexedDepartureCall preset config)}
    (run : SeatRun ref electra pq w u calls) :
    getTotalActiveBalance u = getTotalActiveBalance w :=
  total_eq_of_agree pq run.slot run.agree run.active fun p v found => by
    obtain ⟨w, read, -, same⟩ := run.keep p v found
    exact ⟨w, read, same⟩

private theorem SeatRun.trans {f : Fork} {ref : ValidatorIndex → Gwei} {electra : .pectra ≤ f}
    {pq : .pq ≤ f} {w u t : BeaconState preset f}
    {first second : List (IndexedDepartureCall preset config)}
    (one : SeatRun ref electra pq w u first) (two : SeatRun ref electra pq u t second) :
    SeatRun ref electra pq w t (first ++ second) := by
  have epoch : getCurrentEpoch u = getCurrentEpoch w := by
    simp only [getCurrentEpoch, one.slot]
  have agree := two.agree
  rw [epoch] at agree
  refine ⟨two.slot.trans one.slot, one.agree.trans agree, fun p => ?_, one.keep.trans two.keep,
    two.exitEpoch.trans one.exitEpoch, two.exitBalance.trans one.exitBalance, ?_,
    one.cover.append two.cover, fun called member => ?_⟩
  · have active := two.active p
    rw [epoch] at active
    exact active.trans (one.active p)
  · simpa only [List.map_append] using one.trace.append two.trace
  · rcases List.mem_append.mp member with early | late
    · exact one.rates called early
    · exact (consolidationChurn_congr one.total).symm.trans (two.rates called late)

/-- A write of no record and no queue, which keeps activity and the validators, books nothing. -/
private theorem SeatRun.of_quiet {f : Fork} (ref : ValidatorIndex → Gwei)
    {electra : .pectra ≤ f} {pq : .pq ≤ f} {w u : BeaconState preset f}
    (records' : u.attesterRecords = w.attesterRecords) (slot : u.slot = w.slot)
    (active : ∀ p, isActiveAt u (getCurrentEpoch w) p = isActiveAt w (getCurrentEpoch w) p)
    (keep : Keep w u) (queues : departureQueues electra u = departureQueues electra w) :
    SeatRun (config := config) ref electra pq w u [] := by
  have same : records u pq = records w pq := by simp only [records, records']
  have exitEpoch := congrArg Prod.fst queues
  have exitBalance := congrArg (fun q => q.2.1) queues
  have consolidationEpoch := congrArg (fun q => q.2.2.1) queues
  have consolidationBalance := congrArg (fun q => q.2.2.2.1) queues
  change u.earliestExitEpoch electra = w.earliestExitEpoch electra at exitEpoch
  change u.exitBalanceToConsume electra = w.exitBalanceToConsume electra at exitBalance
  change u.earliestConsolidationEpoch electra = w.earliestConsolidationEpoch electra
    at consolidationEpoch
  change u.consolidationBalanceToConsume electra = w.consolidationBalanceToConsume electra
    at consolidationBalance
  refine ⟨slot, same ▸ .refl _ _, active, keep, exitEpoch, exitBalance, ?_,
    .of_records ref fun _ _ v => ?_, by simp⟩
  · rw [consolidationEpoch, consolidationBalance]
    exact .nil _ _
  · rw [getAttesterRecord?_eq_find, getAttesterRecord?_eq_find]
    exact congrArg (List.find? _) same

/-- A pushed record with no exit covers no handover. -/
private theorem cover_of_push {f : Fork} {pq : .pq ≤ f} {u t : BeaconState preset f}
    (ref : ValidatorIndex → Gwei) {r : AttesterRecord}
    (far : r.attesterExitEpoch = FAR_FUTURE_EPOCH) (pushed : records t pq = records u pq ++ [r]) :
    HandoverCover (config := config) ref u t [] := by
  intro uPq tPq v next found finite different
  have list : records t tPq = records u uPq ++ [r] := pushed
  rw [getAttesterRecord?_eq_find, list, List.find?_append] at found
  rw [getAttesterRecord?_eq_find] at different
  cases old : (records u uPq).find? (·.validatorIndex == v) with
  | some r' =>
    rw [old, Option.some_or] at found
    rw [old, found] at different
    exact absurd rfl different
  | none =>
    rw [old, Option.none_or] at found
    have same := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
    subst same
    exact absurd far finite

/-- A move into the attesting set books one call, at the churn of its input. -/
private theorem move_step {f : Fork} {electra : .pectra ≤ f} {pq : .pq ≤ f}
    {u t : BeaconState preset f} (ref : ValidatorIndex → Gwei) {index : ValidatorIndex}
    {balance : Gwei} {b : Epoch}
    (moved : moveToAttestingSet config u pq index balance = .ok (t, b)) :
    ∃ called : IndexedDepartureCall preset config,
      called.index = some index.toNat ∧ called.call.amount = balance ∧ called.call.epoch = b ∧
      SeatRun ref electra pq u t [called] := by
  obtain ⟨appended, -, -, -, slot⟩ := moveToAttestingSet_records moved
  have agree := (agree_moveToAttestingSet (epoch := getCurrentEpoch u) (Nat.le_add_right _ _)
    moved).2
  have active := (stepKeeps_moveToAttestingSet moved).2.2 (getCurrentEpoch u)
    (getCurrentEpoch_le_activityFixedEpoch u)
  have keep : Keep u t := by
    obtain ⟨v, read, each⟩ := moveToAttestingSet_validators moved
    intro p old found
    rw [each p]
    split
    · rename_i same
      subst same
      obtain rfl := Option.some.inj (found.symm.trans read)
      refine ⟨_, rfl, ?_⟩
      split <;> exact ⟨rfl, rfl⟩
    · exact ⟨old, found, rfl, rfl⟩
  have cover := cover_of_push (config := config) ref rfl appended
  unfold moveToAttestingSet at moved
  obtain ⟨⟨booked, epoch⟩, churned, rest⟩ := bind_ok_iff.mp moved
  obtain ⟨call, earliest, available, amount, placed, left, rate, -⟩ :=
    consolidationQueueCall_of_computed (Nat.le_trans (by decide) pq) churned
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churned
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have queues : t.earliestExitEpoch electra = u.earliestExitEpoch electra ∧
      t.exitBalanceToConsume electra = u.exitBalanceToConsume electra ∧
      t.earliestConsolidationEpoch electra = run.epoch ∧
      t.consolidationBalanceToConsume electra = run.left := by
    obtain ⟨v, -, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · obtain ⟨_, set, rest⟩ := bind_ok_iff.mp rest
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, -⟩ := rest
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, -⟩ := rest
      exact ⟨rfl, rfl, rfl, rfl⟩
  have epochOut : b = run.epoch := by
    obtain ⟨v, -, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      exact rest.2.symm
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      exact rest.2.symm
  refine ⟨⟨some index.toNat, call, none, by simp, nofun⟩, rfl, amount, placed.trans epochOut.symm,
    slot, agree, active, keep, queues.1, queues.2.1, ?_, cover.mono (fun _ => rfl) nofun,
    fun called member => ?_⟩
  · change DepartureQueueTrace _ _ [call] _ _
    rw [queues.2.2.1, queues.2.2.2]
    have trace := DepartureQueueTrace.cons call (.nil call.epoch call.left)
    rw [earliest, available, placed, left] at trace
    exact trace
  · obtain rfl := List.mem_singleton.mp member
    exact rate

/-- A write at a position that the test rejects before and after keeps the first match. -/
private theorem find?_set_of_false {α : Type} {p : α → Bool} :
    ∀ (l : List α) (k : Nat) (r : α), (∀ h : k < l.length, p l[k] = false) → p r = false →
      (l.set k r).find? p = l.find? p
  | [], _, _, _, _ => rfl
  | a :: l, 0, r, old, new => by
    have before : p a = false := old (by simp)
    simp only [List.set_cons_zero, List.find?_cons, new, before]
  | a :: l, k + 1, r, old, new => by
    simp only [List.set_cons_succ, List.find?_cons]
    rw [find?_set_of_false l k r (fun h => old (by simpa using h)) new]

/-- A write at the first match of a test, with a record that the test accepts, is found. -/
private theorem find?_set_of_findIdx? {α : Type} {p : α → Bool} {l : List α} {k : Nat}
    {r : α} (position : l.findIdx? p = some k) (accept : p r = true) :
    (l.set k r).find? p = some r := by
  obtain ⟨hk, -, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp position
  refine List.find?_eq_some_iff_getElem.mpr ⟨accept, k, by simpa using hk, by simp, fun j hj => ?_⟩
  rw [List.getElem_set_ne (Nat.ne_of_lt hj).symm]
  simpa using earlier j hj

/-- A replacement books one call, whose epoch ends the replaced holder's first record.

The entrant has no record, and the replaced holder has one that ends after the epoch. -/
private theorem replace_step {f : Fork} {electra : .pectra ≤ f} {pq : .pq ≤ f}
    {u t : BeaconState preset f} {ref : ValidatorIndex → Gwei} {replaced index : ValidatorIndex}
    {balance : Gwei}
    (fresh : index ∉ (records u pq).map (·.validatorIndex))
    (held : replaced ∈ (records u pq).map (·.validatorIndex))
    (holder : getCurrentEpoch u < FAR_FUTURE_EPOCH → ∀ k (h : k < (records u pq).length),
      (records u pq).findIdx? (·.validatorIndex == replaced) = some k →
        getCurrentEpoch u < (records u pq)[k].attesterExitEpoch)
    (bound : ref replaced ≤ balance)
    (entrant : balance.toNat ≤ max (ref index).toNat
      (max preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat))
    (replace : replaceAttestingValidator config u pq replaced index balance = .ok t) :
    ∃ called : IndexedDepartureCall preset config,
      called.index = some replaced.toNat ∧ SeatRun ref electra pq u t [called] := by
  obtain ⟨b, k, hk, position, written, tEarliest, -, booked, -⟩ :=
    replaceAttestingValidator_records fresh held replace
  have live : getCurrentEpoch u < FAR_FUTURE_EPOCH := by
    apply UInt64.lt_iff_toNat_lt.mpr
    have := b.toNat_lt
    change _ < 2 ^ 64 - 1
    omega
  have agree := agree_replaceAttestingValidator (epoch := getCurrentEpoch u)
    (Nat.le_add_right _ _)
    (fun r member named => absurd (List.mem_map.mpr ⟨r, member, named⟩) fresh)
    (holder live) replace
  obtain ⟨m, bm, recs, moved, rfl⟩ := replaceAttestingValidator_move replace
  obtain ⟨-, mEarliest, -, -, -⟩ := moveToAttestingSet_records moved
  obtain ⟨called, -, amount, epoch, run⟩ := move_step (electra := electra) ref moved
  have same : called.call.epoch = b := by
    rw [epoch, ← tEarliest]
    exact mEarliest.symm
  refine ⟨⟨some replaced.toNat, called.call, none, by simp, nofun⟩, rfl, agree.1, agree.2,
    run.active, run.keep, run.exitEpoch, run.exitBalance, run.trace, ?_, fun c member => ?_⟩
  swap
  · obtain rfl := List.mem_singleton.mp member
    exact run.rates called (List.mem_singleton_self _)
  have hit : (records u pq)[k].validatorIndex = replaced := by
    obtain ⟨_, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp position
    simpa using hit
  intro uPq tPq v next found finite different
  have list : records { m with attesterRecords := recs } tPq =
      (records u uPq).set k { (records u uPq)[k] with attesterExitEpoch := b } ++
        [⟨index, b, FAR_FUTURE_EPOCH⟩] := written
  rw [getAttesterRecord?_eq_find, list, List.find?_append] at found
  rw [getAttesterRecord?_eq_find] at different
  by_cases named : v = replaced
  · subst named
    rw [find?_set_of_findIdx? position (by simpa using hit), Option.some_or] at found
    cases found
    refine ⟨_, List.mem_singleton_self _, rfl, same, amount ▸ bound, index, amount ▸ entrant⟩
  · rw [find?_set_of_false _ k _ (fun h => by simpa [hit] using Ne.symm named)
      (by simpa [hit] using Ne.symm named)] at found
    cases old : (records u uPq).find? (·.validatorIndex == v) with
    | some r' =>
      rw [old, Option.some_or] at found
      rw [old, found] at different
      exact absurd rfl different
    | none =>
      rw [old, Option.none_or] at found
      have last := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
      subst last
      exact absurd rfl finite

/-- A seat balance is at most the effective balance or the larger cap. -/
private theorem seat_le {f : Fork} {u : BeaconState preset f} {index : ValidatorIndex}
    {seat : Gwei} (computed : getSeatEffectiveBalance u index = .ok seat) :
    seat.toNat ≤ max (effectiveAtIndex u index).toNat
      (max preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) := by
  simp only [getSeatEffectiveBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at computed
  obtain ⟨v, found, _, _, rfl⟩ := computed
  have read := getValidator_eq_ok_iff.mp found
  have effective : effectiveAtIndex u index = v.effectiveBalance := by
    simp [effectiveAtIndex, read]
  have cap : (getMaxEffectiveBalance preset v).toNat ≤
      max preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
    unfold getMaxEffectiveBalance
    split <;> omega
  rw [effective, UInt64.toNat_max, UInt64.toNat_min]
  omega

/-- A validator named by a record keeps a record in an agreeing list. -/
private theorem agree_mem {epoch : Epoch} {xs ys : List AttesterRecord}
    (agree : Agree epoch xs ys) {index : ValidatorIndex} {r : AttesterRecord}
    (found : xs.find? (·.validatorIndex == index) = some r) :
    index ∈ ys.map (·.validatorIndex) := by
  obtain ⟨hit, j, hj, rfl, -⟩ := List.find?_eq_some_iff_getElem.mp found
  refine List.mem_map.mpr ⟨_, List.getElem_mem (Nat.lt_of_lt_of_le hj agree.length_le), ?_⟩
  rw [agree.index j hj]
  simpa using hit

/-- The moves of the free seats book one call each. -/
private theorem moves_run {f : Fork} {electra : .pectra ≤ f} {pq : .pq ≤ f}
    {ref : ValidatorIndex → Gwei} {w : BeaconState preset f} :
    ∀ (l : List ValidatorIndex) (u t : BeaconState preset f)
      (calls : List (IndexedDepartureCall preset config)),
      SeatRun ref electra pq w u calls →
      l.foldlM (init := u) (fun state index => do
          let seatBalance ← getSeatEffectiveBalance state index
          return (← moveToAttestingSet config state pq index seatBalance).1) = .ok t →
      ∃ more, SeatRun ref electra pq w t (calls ++ more) ∧
        (records t pq).map (·.validatorIndex) = (records u pq).map (·.validatorIndex) ++ l
  | [], u, t, calls, run, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨[], by simpa using run, by simp⟩
  | n :: rest, u, t, calls, run, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, ok⟩ := ok
    obtain ⟨_, -, ⟨m', b⟩, movedOk, last⟩ := step
    simp only [pure, Except.pure, Except.ok.injEq] at last
    subst last
    obtain ⟨called, -, -, -, moveRun⟩ := move_step (electra := electra) ref movedOk
    obtain ⟨more, tRun, tIdx⟩ := moves_run rest m' t _ (run.trans moveRun) ok
    refine ⟨[called] ++ more, by simpa using tRun, ?_⟩
    rw [tIdx, (moveToAttestingSet_records movedOk).1]
    simp

/-- The replacements of the seat updates book one call each.

Each entrant has no record, and each replaced holder holds a seat at the start. -/
private theorem replaces_run {f : Fork} {electra : .pectra ≤ f} {pq : .pq ≤ f}
    {ref : ValidatorIndex → Gwei} {w : BeaconState preset f} :
    ∀ (ps : List (ValidatorIndex × ValidatorIndex)) (u t : BeaconState preset f)
      (calls : List (IndexedDepartureCall preset config)),
      SeatRun ref electra pq w u calls → (ps.map Prod.fst).Nodup →
      (∀ p ∈ ps, p.1 ∉ (records u pq).map (·.validatorIndex)) →
      (∀ p ∈ ps, ∃ r, (records w pq).find? (·.validatorIndex == p.2) = some r ∧
        r.attesterExitEpoch = FAR_FUTURE_EPOCH) →
      (∀ p ∈ ps, ∀ (x : BeaconState preset f) (seat : Gwei), Keep w x →
        getSeatEffectiveBalance x p.1 = .ok seat → ref p.2 ≤ seat ∧
          seat.toNat ≤ max (ref p.1).toNat
            (max preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)) →
      ps.foldlM (init := u) (fun state (index, replaced) => do
          let seatBalance ← getSeatEffectiveBalance state index
          replaceAttestingValidator config state pq replaced index seatBalance) = .ok t →
      ∃ more, SeatRun ref electra pq w t (calls ++ more)
  | [], u, t, calls, run, _, _, _, _, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨[], by simpa using run⟩
  | (n, d) :: rest, u, t, calls, run, nodup, fresh, holders, bounds, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, ok⟩ := ok
    obtain ⟨seat, seatOk, replace⟩ := step
    obtain ⟨r, found, seated⟩ := holders (n, d) List.mem_cons_self
    have held := agree_mem run.agree found
    have isFresh := fresh (n, d) List.mem_cons_self
    have epoch : getCurrentEpoch u = getCurrentEpoch w := by
      simp only [getCurrentEpoch, run.slot]
    obtain ⟨bound, entrant⟩ := bounds (n, d) List.mem_cons_self u seat run.keep seatOk
    obtain ⟨called, -, replaceRun⟩ := replace_step (electra := electra) isFresh held
      (fun live k h position => by
        obtain ⟨k', h', position', late⟩ := run.agree.ends found
          (by rw [seated, ← epoch]; exact live)
        rw [position] at position'
        cases position'
        rw [epoch]
        exact late) bound entrant replace
    obtain ⟨b, k, hk, -, written, -⟩ := replaceAttestingValidator_records isFresh held replace
    have mIdx : (records m pq).map (·.validatorIndex) =
        (records u pq).map (·.validatorIndex) ++ [n] := by
      rw [written, List.map_append]
      congr 1
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_map, List.getElem_set]
      split <;> simp_all
    have nodup' := List.nodup_cons.mp nodup
    obtain ⟨more, tRun⟩ := replaces_run rest m t _ (run.trans replaceRun) nodup'.2
      (fun p member => by
        rw [mIdx, List.mem_append, List.mem_singleton]
        rintro (old | same)
        · exact fresh p (List.mem_cons_of_mem _ member) old
        · exact nodup'.1 (same ▸ List.mem_map.mpr ⟨p, member, rfl⟩))
      (fun p member => holders p (List.mem_cons_of_mem _ member))
      (fun p member => bounds p (List.mem_cons_of_mem _ member)) ok
    exact ⟨[called] ++ more, by simpa using tRun⟩

/-- A seat holder outside the top seat candidates weighs at most each of them. -/
private theorem holder_le_top {f : Fork} {pq : .pq ≤ f} {w : BeaconState preset f}
    {index x : ValidatorIndex} {v : Validator}
    (top : index ∈ getTopSeatCandidates config w pq) (notTop : x ∉ getTopSeatCandidates config w pq)
    (seated : hasSeat w pq x = true) (found : w.validators.data[x.toNat]? = some v)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH) :
    effectiveAtIndex w x ≤ effectiveAtIndex w index := by
  by_cases candidate : isSeatCandidate w pq x = true
  · exact effectiveAtIndex_le_of_top top (Array.getElem?_eq_some_iff.mp found).1 candidate notTop
  · -- A holder that is not a candidate is below the activation balance, which the top reaches.
    have low : v.effectiveBalance < preset.MIN_ACTIVATION_BALANCE := by
      simp only [isSeatCandidate, found, far, beq_self_eq_true, seated, Bool.true_or,
        Bool.and_true, Bool.true_and, decide_eq_true_eq] at candidate
      exact UInt64.not_le.mp candidate
    have high : preset.MIN_ACTIVATION_BALANCE ≤ effectiveAtIndex w index := by
      have indexCandidate := isSeatCandidate_of_top top
      unfold isSeatCandidate at indexCandidate
      split at indexCandidate
      · cases indexCandidate
      · rename_i u uFound
        simp only [Bool.and_eq_true, decide_eq_true_eq] at indexCandidate
        simpa [effectiveAtIndex, uFound] using indexCandidate.1.2
    have atX : effectiveAtIndex w x = v.effectiveBalance := by simp [effectiveAtIndex, found]
    rw [atX]
    exact UInt64.le_of_lt (UInt64.lt_of_lt_of_le low high)

/-- From PQ, the seat updates book one call for each seat that they fill.

A newcomer has no record, since every record names an activated validator. -/
private theorem seats_run {f : Fork} {electra : .pectra ≤ f} {pq : .pq ≤ f}
    {w t : BeaconState preset f}
    (activated : ∀ r ∈ records w pq, ∃ v, w.validators.data[r.validatorIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (indexable : w.validators.data.size ≤ 2 ^ 64)
    (computed : processSeatUpdates config w pq = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      SeatRun (effectiveAtIndex w) electra pq w t calls := by
  unfold processSeatUpdates at computed
  obtain ⟨churn, -, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨[], .refl _ _ _ _⟩
  obtain ⟨outside, outsideOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨moved, movedOk, replacedOk⟩ := bind_ok_iff.mp computed
  have idx : getAttesterIndices w pq = (records w pq).map (·.validatorIndex) := rfl
  -- A holder is an index with a record and a seat.
  have holderIff : ∀ n, n ∈ getSeatHolders w pq ↔
      n ∈ (records w pq).map (·.validatorIndex) ∧ hasSeat w pq n = true := fun n => by
    unfold getSeatHolders
    rw [List.mem_filter, idx]
  -- A newcomer has no record.
  have fresh : ∀ n ∈ (getTopSeatCandidates config w pq).filter
      (!(getSeatHolders w pq).contains ·), n ∉ (records w pq).map (·.validatorIndex) := by
    intro n member inIdx
    rw [List.mem_filter] at member
    obtain ⟨top, notHolder⟩ := member
    have notHolder : n ∉ getSeatHolders w pq := by simpa using notHolder
    have cand := isSeatCandidate_of_top top
    unfold isSeatCandidate at cand
    split at cand
    · simp at cand
    rename_i v read
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at cand
    obtain ⟨⟨-, -⟩, (seat | refill) | ⟨-, eligible⟩⟩ := cand
    · exact notHolder ((holderIff n).mpr ⟨inIdx, seat⟩)
    · unfold isRefillCandidate at refill
      rw [read] at refill
      simp at refill
      exact refill.1.1.2 (idx ▸ inIdx)
    · obtain ⟨r, member, rfl⟩ := List.mem_map.mp inIdx
      unfold isEligibleForActivation at eligible
      simp only [Bool.and_eq_true, beq_iff_eq] at eligible
      obtain ⟨v', read', notFar⟩ := activated r member
      obtain rfl := Option.some.inj (read'.symm.trans read)
      exact notFar eligible.2
  have nodupNew : ((getTopSeatCandidates config w pq).filter
      (!(getSeatHolders w pq).contains ·)).Nodup := (getTopSeatCandidates_nodup indexable).filter _
  obtain ⟨first, firstRun, mIdx⟩ := moves_run _ w moved [] (.refl _ _ _ _) movedOk
  have apart : ∀ k, ∀ a ∈ ((getTopSeatCandidates config w pq).filter
      (!(getSeatHolders w pq).contains ·)).take k, ∀ b ∈ ((getTopSeatCandidates config w pq).filter
      (!(getSeatHolders w pq).contains ·)).drop k, a ≠ b := fun k => by
    have := List.take_append_drop k ((getTopSeatCandidates config w pq).filter
      (!(getSeatHolders w pq).contains ·))
    rw [← this] at nodupNew
    exact (List.nodup_append.mp nodupNew).2.2
  -- A displaced holder is a holder outside the top set, with no exit.
  have displaced : ∀ x ∈ (outside.mergeSort fun (b, i) (c, j) => b < c || (b == c && j ≤ i)).map
      (·.2), x ∈ getSeatHolders w pq ∧ x ∉ getTopSeatCandidates config w pq ∧
        ∃ v, w.validators.data[x.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH := by
    intro x member
    obtain ⟨e, inSorted, rfl⟩ := List.mem_map.mp member
    obtain ⟨y, inHolders, image⟩ :=
      mem_of_filterMapM_ok outsideOk e (List.mem_mergeSort.mp inSorted)
    obtain ⟨heldIn, notTop⟩ := List.mem_filter.mp inHolders
    obtain ⟨v, vOk, image⟩ := bind_ok_iff.mp image
    split at image
    · rename_i kept
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at image
      subst image
      refine ⟨heldIn, by simpa using notTop, v, getValidator_eq_ok_iff.mp vOk, ?_⟩
      exact beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ kept).1
    · simp [pure, Except.pure] at image
  obtain ⟨second, secondRun⟩ := replaces_run _ moved t _ firstRun
    (nodup_map_fst_zip _ _ (nodupNew.sublist (List.drop_sublist _ _)))
    (fun p member => by
      have early := (List.of_mem_zip member).1
      rw [mIdx, List.mem_append]
      rintro (old | taken)
      · exact fresh p.1 (List.mem_of_mem_drop early) old
      · exact apart _ _ taken _ early rfl)
    (fun p member => by
      obtain ⟨heldIn, -, -⟩ := displaced p.2 (List.of_mem_zip member).2
      obtain ⟨r, found, far⟩ := find?_of_hasSeat ((holderIff _).mp heldIn).2
      exact ⟨r, found, far⟩)
    (fun p member x seat keep seatOk => by
      have top := (List.mem_filter.mp (List.mem_of_mem_drop (List.of_mem_zip member).1)).1
      obtain ⟨heldIn, notTop, v, found, far⟩ := displaced p.2 (List.of_mem_zip member).2
      have candidate := isSeatCandidate_of_top top
      obtain ⟨u, uFound⟩ : ∃ u, w.validators.data[p.1.toNat]? = some u := by
        unfold isSeatCandidate at candidate
        split at candidate
        · cases candidate
        · exact ⟨_, ‹_›⟩
      have same := keep.effectiveAtIndex uFound
      refine ⟨UInt64.le_trans (holder_le_top top notTop ((holderIff _).mp heldIn).2 found far)
        ?_, same ▸ seat_le seatOk⟩
      obtain ⟨wv, wOk, wLe⟩ := effectiveBalance_le_getSeatEffectiveBalance seatOk
      have atW : effectiveAtIndex x p.1 = wv.effectiveBalance := by
        simp [effectiveAtIndex, getValidator_eq_ok_iff.mp wOk]
      rw [← same, atW]
      exact wLe)
    replacedOk
  exact ⟨_, secondRun⟩

/-! ## The pending deposits -/

/-- A new validator writes no record and keeps both departure queues. -/
private theorem addValidator_quiet {f : Fork} (electra : .pectra ≤ f)
    {s t : BeaconState preset f} {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey withdrawalCredentials amount = .ok t) :
    t.attesterRecords = s.attesterRecords ∧
      departureQueues electra t = departureQueues electra s := by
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

/-- A pending deposit keeps the exit and effective balance of each validator. -/
private theorem keep_of_deposit {f : Fork} {pq : .pq ≤ f} {a b : BeaconState preset f}
    {d : PendingDeposit} (run : applyPendingDepositPq config checks a pq d = .ok b) :
    Keep a b := fun p v found => by
  obtain ⟨w, read, exit, -, -⟩ := (farWrites_applyPendingDepositPq run).validators p v found
  obtain ⟨w', read', effective⟩ := applyPendingDeposit_effectiveBalance_at run p v found
  obtain rfl := Option.some.inj (read.symm.trans read')
  exact ⟨w, read, exit, effective⟩

/-- Each validator active at the epoch has the effective balance of a reference. -/
private def ActiveRef {f : Fork} (ref : ValidatorIndex → Gwei) (a : BeaconState preset f) :
    Prop :=
  ∀ j : ValidatorIndex, isActiveAt a (getCurrentEpoch a) j.toNat = true →
    effectiveAtIndex a j = ref j

/-- A run keeps the effective balance of each active validator. -/
private theorem ActiveRef.of_run {f : Fork} {ref other : ValidatorIndex → Gwei}
    {electra : .pectra ≤ f} {pq : .pq ≤ f} {a b : BeaconState preset f}
    {calls : List (IndexedDepartureCall preset config)}
    (run : SeatRun other electra pq a b calls) (held : ActiveRef ref a) : ActiveRef ref b := by
  intro j active
  have epoch : getCurrentEpoch b = getCurrentEpoch a := by simp only [getCurrentEpoch, run.slot]
  rw [epoch, run.active] at active
  obtain ⟨v, read, -⟩ := isActiveAt_eq_true_iff.mp active
  rw [run.keep.effectiveAtIndex read]
  exact held j active

/-- A top-up books one call when its validator replaces a holder, and else nothing. -/
private theorem topUp_run {f : Fork} {electra : .pectra ≤ f} {pq : .pq ≤ f}
    {ref : ValidatorIndex → Gwei} {a b : BeaconState preset f} {index : ValidatorIndex}
    {amount : Gwei} (held : ActiveRef ref a)
    (computed : applyTopUp config a pq index amount = .ok b) :
    ∃ calls : List (IndexedDepartureCall preset config), SeatRun ref electra pq a b calls := by
  unfold applyTopUp at computed
  obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨inside, -, same⟩ := increaseBalance_eq_ok_iff.mp credit
  have first : SeatRun (config := config) ref electra pq a credited [] := by
    rw [same]
    exact .of_quiet ref rfl rfl (fun _ => rfl) (.of_data rfl) rfl
  have heldC : ActiveRef ref credited := by
    rw [same]
    exact held
  split at rest
  case isFalse =>
    cases rest
    exact ⟨[], first⟩
  rename_i refill
  obtain ⟨seat, seatOk, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨⟨t', won⟩, replaced, rest⟩ := bind_ok_iff.mp rest
  cases rest
  rcases replaceSmallestAttestingValidator_cases replaced with ⟨-, rfl⟩ | ⟨rfl, -⟩
  · exact ⟨[], first⟩
  obtain ⟨-, holder, v, -, -, member, vOk, lt, -, replaceOk⟩ :=
    replaceSmallestAttestingValidator_best replaced
  -- The refill candidate has no record and is active.
  unfold isRefillCandidate at refill
  split at refill
  · cases refill
  rename_i entrant entrantFound
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at refill
  have fresh : index ∉ (records credited pq).map (·.validatorIndex) := by
    intro listed
    have absent := refill.1.1.2
    rw [show getAttesterIndices credited pq = (records credited pq).map (·.validatorIndex)
      from rfl] at absent
    simp [listed] at absent
  have entrantActive : isActiveAt credited (getCurrentEpoch credited) index.toNat = true := by
    simp only [isActiveAt, entrantFound, Option.map_some, Option.getD_some]
    exact refill.2
  -- The replaced holder holds a seat and attests.
  simp only [getReplaceableValidatorIndices, List.mem_filter, Bool.and_eq_true] at member
  obtain ⟨attesting, seated, -⟩ := member
  have attesting := (mem_getActiveValidatorIndices_pq pq).mp attesting
  have holderActive := (isAttestingValidator_iff.mp attesting).2
  obtain ⟨r, found, far⟩ := find?_of_hasSeat seated
  have effective : ref holder = v.effectiveBalance := by
    rw [← heldC holder holderActive]
    simp [effectiveAtIndex, getValidator_eq_ok_iff.mp vOk]
  obtain ⟨called, -, replaceRun⟩ := replace_step (electra := electra) (ref := ref) fresh
    (agree_mem (.refl 0 _) found)
    (fun live k h position => by
      obtain ⟨k', h', position', late⟩ := (Agree.refl _ _).ends found (by rw [far]; exact live)
      rw [position] at position'
      cases position'
      exact late)
    (effective ▸ UInt64.le_of_lt lt) (heldC index entrantActive ▸ seat_le seatOk) replaceOk
  exact ⟨[] ++ [called], first.trans replaceRun⟩

/-- From PQ, a pending deposit books a call only for a top-up that replaces a holder. -/
private theorem deposit_run {f : Fork} {electra : .pectra ≤ f} {pq : .pq ≤ f}
    {ref : ValidatorIndex → Gwei} {a b : BeaconState preset f} {d : PendingDeposit}
    (held : ActiveRef ref a) (computed : applyPendingDepositPq config checks a pq d = .ok b) :
    ∃ calls : List (IndexedDepartureCall preset config), SeatRun ref electra pq a b calls := by
  have slot := (applyPendingDepositPq_forkActiveAt computed).1
  have active := (stepKeeps_applyPendingDepositPq computed).2.2 (getCurrentEpoch a)
    (getCurrentEpoch_le_activityFixedEpoch a)
  have keep := keep_of_deposit computed
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, top⟩ := computed
    exact topUp_run held top
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
  cases creates
  · cases rest
    exact ⟨[], .refl _ _ _ _⟩
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, _, added, add, v, found, branch⟩ := rest
  obtain ⟨addRecords, addQueues⟩ := addValidator_quiet electra add
  refine ⟨[], .of_quiet ref ?_ slot active keep ?_⟩
  all_goals
    split at branch
    · simp only [pure, Except.pure, Except.ok.injEq] at branch
      subst branch
      first | exact addRecords | exact addQueues
    · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at branch
      obtain ⟨_, -, set⟩ := branch
      obtain ⟨_, rfl⟩ := setValidator_ok set
      first | exact addRecords | exact addQueues

/-- From PQ, the pending deposits book one call for each holder that a top-up replaces. -/
private theorem deposits_run {f : Fork} {electra : .pectra ≤ f} (pq : .pq ≤ f)
    {w t : BeaconState preset f}
    (computed : processPendingDepositsAtFork config checks w electra = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      SeatRun (effectiveAtIndex w) electra pq w t calls := by
  unfold processPendingDepositsAtFork at computed
  rw [dite_eq_left pq] at computed
  refine (processPendingDeposits_of (fun a b => ActiveRef (effectiveAtIndex w) a →
      ActiveRef (effectiveAtIndex w) b ∧ ∃ calls : List (IndexedDepartureCall preset config),
        SeatRun (effectiveAtIndex w) electra pq a b calls)
    (fun _ held => ⟨held, [], .refl _ _ _ _⟩)
    (fun one two held => ?_) (fun step held => ?_)
    (fun _ _ _ held => ⟨held, [], .of_quiet _ rfl rfl (fun _ => rfl) (.of_data rfl) rfl⟩)
    computed (fun _ _ => rfl)).2
  · obtain ⟨middle, first, firstRun⟩ := one held
    obtain ⟨last, second, secondRun⟩ := two middle
    exact ⟨last, _, firstRun.trans secondRun⟩
  · obtain ⟨calls, run⟩ := deposit_run held step
    exact ⟨held.of_run run, calls, run⟩

/-! ## The other stages of the epoch -/

/-- From PQ, every epoch stage keeps both departure queues.

The registry updates and the pending deposits are the exceptions. -/
private theorem queues_epochStage {f : Fork} {stage : EpochStage} {s t : BeaconState preset f}
    (electra : .pectra ≤ f) (pq : .pq ≤ f) (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits) :
    departureQueues electra t = departureQueues electra s := by
  have capella : .shapella ≤ f := Nat.le_trans (by decide) electra
  have altair : .altair ≤ f := Nat.le_trans (by decide) electra
  cases stage <;> simp only [EpochStage.Edge, electra, capella, altair, pq,
    ↓reduceDIte] at edge
  case registry => exact absurd rfl other.1
  case pendingDeposits => exact absurd rfl other.2
  case justification => exact justification_departureQueues electra edge
  case inactivity => exact inactivity_departureQueues electra edge
  case rewards => exact rewards_departureQueues electra edge
  case reserveRewards =>
    exact processReserveRewards_rel
      (fun a b => departureQueues electra b = departureQueues electra a) (fun _ => rfl)
      (fun one two => two.trans one)
      (fun ok => by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok; rfl) edge
  case slashings => exact slashingPenalties_departureQueues electra edge
  case eth1Reset =>
    split at edge
    · unfold processEth1DataReset at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · exact edge ▸ rfl
  case pendingConsolidations => exact processPendingConsolidations_departureQueues electra edge
  case effectiveBalances => exact effectiveBalances_departureQueues electra edge
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    rfl
  case history =>
    unfold processHistoricalSummariesUpdate at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals rfl
  case participation =>
    subst edge
    rfl
  case syncCommittees =>
    split at edge
    · rename_i during
      exact absurd pq (Nat.not_le_of_lt during.2)
    · exact edge ▸ rfl
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · exact edge ▸ rfl
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      rfl
    · exact edge ▸ rfl
  case ptcWindow =>
    split at edge
    · rw [processPtcWindow_eq] at edge
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · exact edge ▸ rfl
  case preregistrationExpiry =>
    subst edge
    rfl

/-! ## The exits that the epoch writes -/

/-- Each validator keeps its exit, or an unset exit becomes one at most a bound. -/
private def ExitStep {f : Fork} (bound : Nat) (a b : BeaconState preset f) : Prop :=
  ∀ (p : Nat) (v : Validator), a.validators.data[p]? = some v →
    ∃ w, b.validators.data[p]? = some w ∧ (w.exitEpoch = v.exitEpoch ∨
      v.exitEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ bound)

private theorem ExitStep.trans {f : Fork} {bound : Nat} {a b c : BeaconState preset f}
    (one : ExitStep bound a b) (two : ExitStep bound b c) : ExitStep bound a c := by
  intro p v found
  obtain ⟨m, middle, first⟩ := one p v found
  obtain ⟨w, last, second⟩ := two p m middle
  refine ⟨w, last, ?_⟩
  rcases first with same | ⟨far, low⟩
  · rcases second with same' | ⟨far', low'⟩
    · exact .inl (same'.trans same)
    · exact .inr ⟨same ▸ far', low'⟩
  · rcases second with same' | ⟨-, low'⟩
    · exact .inr ⟨far, same' ▸ low⟩
    · exact .inr ⟨far, low'⟩

private theorem ExitStep.of_exits {f : Fork} {bound : Nat} {a b : BeaconState preset f}
    (exits : ∀ (p : Nat) (v : Validator), a.validators.data[p]? = some v →
      ∃ w, b.validators.data[p]? = some w ∧ w.exitEpoch = v.exitEpoch) : ExitStep bound a b :=
  fun p v found => by
    obtain ⟨w, read, same⟩ := exits p v found
    exact ⟨w, read, .inl same⟩

private theorem Keep.exitStep {f : Fork} {bound : Nat} {a b : BeaconState preset f}
    (kept : Keep a b) : ExitStep bound a b :=
  .of_exits fun p v found => by
    obtain ⟨w, read, exit, -⟩ := kept p v found
    exact ⟨w, read, exit⟩

/-- Coverage up to a state, then exits that are kept or set at most the bound, cover a run. -/
private theorem PqCoverage.of_exitStep {f : Fork} {bound : Nat} {s t u : BeaconState preset f}
    {calls : List (IndexedDepartureCall preset config)} (covered : DepartureCoverage s t calls)
    (size : s.validators.data.size ≤ t.validators.data.size) (exits : ExitStep bound t u) :
    PqCoverage bound s u calls := by
  intro i old next before after unset assigned
  obtain ⟨middle, middleFound⟩ : ∃ middle, t.validators.data[i]? = some middle := by
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    exact ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside size)⟩
  obtain ⟨last, lastFound, step⟩ := exits i middle middleFound
  obtain rfl := Option.some.inj (lastFound.symm.trans after)
  rcases step with same | ⟨far, low⟩
  · obtain ⟨called, member, index, epoch, amount⟩ :=
      covered i old middle before middleFound unset (same ▸ assigned)
    exact .inl ⟨called, member, index, epoch.trans same.symm, amount⟩
  · exact .inr low

/-- The exits of the unseated entrants write only validators with no exit, at the epoch.

They keep the records, the slot, both departure queues and each effective balance. -/
private theorem unseated_frame {f : Fork} (electra : .pectra ≤ f) {s t : BeaconState preset f}
    (computed : exitUnseatedEntrants config s = .ok t) :
    t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot ∧
      departureQueues electra t = departureQueues electra s ∧
      effectiveAtIndex t = effectiveAtIndex s ∧ ExitStep (getCurrentEpoch s).toNat s t := by
  refine exitUnseatedEntrants_of (fun a b => b.attesterRecords = a.attesterRecords ∧
      b.slot = a.slot ∧ departureQueues electra b = departureQueues electra a ∧
      effectiveAtIndex b = effectiveAtIndex a ∧ ExitStep (getCurrentEpoch s).toNat a b)
    (fun _ => ⟨rfl, rfl, rfl, rfl, .of_exits fun _ v found => ⟨v, found, rfl⟩⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2.1.trans one.2.2.2.1, one.2.2.2.2.trans two.2.2.2.2⟩)
    (fun {a b position v withdrawable} found far _ _ set => ?_) computed
  have read := getValidatorAt_eq_ok_iff.mp found
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, rfl, rfl, ?_, fun p old before => ?_⟩
  · funext j
    unfold EthLib.Consensus.effectiveAtIndex
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set]
    split
    · rename_i same
      rw [← same, read]
      rfl
    · rfl
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set]
    split
    · rename_i same
      subst same
      obtain rfl := Option.some.inj (before.symm.trans read)
      exact ⟨_, rfl, .inr ⟨far, Nat.le_refl _⟩⟩
    · exact ⟨old, before, .inl rfl⟩

/-! ## The ejections -/

/-- From PQ, a run of the ejections of the registry updates from `w` to `u`, with its exit calls.

The run keeps the records, the slot, the activity at the epoch and each effective balance.

It traces the exit queue through its calls, which cover its exits, and keeps the other queue.

Each call reads the exit churn of `w`. -/
private structure EjectRun {f : Fork} (electra : .pectra ≤ f) (w u : BeaconState preset f)
    (calls : List (IndexedDepartureCall preset config)) : Prop where
  marks : Marks w u
  active : ∀ p, isActiveAt u (getCurrentEpoch w) p = isActiveAt w (getCurrentEpoch w) p
  size : u.validators.data.size = w.validators.data.size
  effective : ∀ (p : Nat) (v x : Validator), w.validators.data[p]? = some v →
    u.validators.data[p]? = some x → x.effectiveBalance = v.effectiveBalance
  life : RegistryLifecycle w u
  covered : DepartureCoverage w u calls
  trace : DepartureQueueTrace (w.earliestExitEpoch electra) (w.exitBalanceToConsume electra)
    (calls.map (·.call)) (u.earliestExitEpoch electra) (u.exitBalanceToConsume electra)
  consolidations : (departureQueues electra u).2.2 = (departureQueues electra w).2.2
  rates : ∀ called ∈ calls, exitChurnLimit config w = .ok called.call.rate

/-- A validator of the first state has one in the second, with its effective balance. -/
private theorem EjectRun.read {f : Fork} {electra : .pectra ≤ f} {w u : BeaconState preset f}
    {calls : List (IndexedDepartureCall preset config)} (run : EjectRun electra w u calls)
    (p : Nat) (v : Validator) (found : w.validators.data[p]? = some v) :
    ∃ x, u.validators.data[p]? = some x ∧ x.effectiveBalance = v.effectiveBalance := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have read := Array.getElem?_eq_getElem (run.size ▸ inside : p < u.validators.data.size)
  exact ⟨_, read, run.effective p v _ found read⟩

/-- A run of ejections reaches a state with the total active balance of its start. -/
private theorem EjectRun.total {f : Fork} {electra : .pectra ≤ f} (pq : .pq ≤ f)
    {w u : BeaconState preset f} {calls : List (IndexedDepartureCall preset config)}
    (run : EjectRun electra w u calls) : getTotalActiveBalance u = getTotalActiveBalance w := by
  have same : records u pq = records w pq := by simp only [records, run.marks.1]
  exact total_eq_of_agree pq run.marks.2.1 (same ▸ .refl _ _) run.active run.read

private theorem EjectRun.refl {f : Fork} (electra : .pectra ≤ f) (w : BeaconState preset f) :
    EjectRun (config := config) electra w w [] := by
  refine ⟨.refl _, fun _ => rfl, rfl, fun p v x found read => ?_, .refl _,
    DepartureCoverage.of_data rfl, .nil _ _, rfl, by simp⟩
  obtain rfl := Option.some.inj (found.symm.trans read)
  rfl

private theorem EjectRun.trans {f : Fork} {electra : .pectra ≤ f} (pq : .pq ≤ f)
    {w u t : BeaconState preset f} {first second : List (IndexedDepartureCall preset config)}
    (one : EjectRun electra w u first) (two : EjectRun electra u t second) :
    EjectRun electra w t (first ++ second) := by
  have epoch : getCurrentEpoch u = getCurrentEpoch w := by
    simp only [getCurrentEpoch, one.marks.2.1]
  refine ⟨one.marks.trans two.marks, fun p => ?_, two.size.trans one.size,
    fun p v x found read => ?_, one.life.trans two.life,
    one.covered.append two.covered one.life two.life one.effective, ?_,
    two.consolidations.trans one.consolidations, fun called member => ?_⟩
  · have active := two.active p
    rw [epoch] at active
    exact active.trans (one.active p)
  · obtain ⟨m, middle, same⟩ := one.read p v found
    exact (two.effective p m x middle read).trans same
  · simpa only [List.map_append] using one.trace.append two.trace
  · rcases List.mem_append.mp member with early | late
    · exact one.rates called early
    · exact (exitChurn_congr (one.total pq)).symm.trans (two.rates called late)

/-- From PQ, one entry of the registry updates is an ejection or keeps the exit queue. -/
private theorem eject_step {f : Fork} {electra : .pectra ≤ f} (pq : .pq ≤ f)
    {u t : BeaconState preset f} {index : Nat} (indexable : u.RegistryIndexable)
    (ok : updateRegistryEntryElectra config 0 u index = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config), EjectRun electra u t calls := by
  obtain ⟨calls, trace, covered, -, sites⟩ := registry_entry_exit_site electra indexable ok
  have keeps := (blockKeeps_updateRegistryEntryElectra
    (fun early => absurd pq (Nat.not_le_of_lt early)) ok).1
  have size := (sameSizes_updateRegistryEntryElectra ok).1
  have kept := effectiveKept_registryElectra ok
  have life : RegistryLifecycle u t := by
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨validator, found, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, set⟩ := ok
      exact .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, exited⟩ := ok
      exact registryLifecycle_initiateValidatorExit exited
    split at ok
    · rename_i eligible
      simp only [Bool.and_eq_true, decide_eq_true_eq] at eligible
      exact absurd eligible.1 (Nat.not_lt_of_le pq)
    · cases ok
      exact .refl _
  have consolidations : (departureQueues electra t).2.2 = (departureQueues electra u).2.2 := by
    rcases registryEntry_departureQueues electra ok with frame | ⟨_, initiated⟩
    · exact congrArg (fun q => q.2.2) frame
    · exact initiateExit_consolidationFrame electra initiated
  refine ⟨calls, marks_updateRegistryEntryElectra pq ok,
    keeps.2.2 (getCurrentEpoch u) (getCurrentEpoch_le_activityFixedEpoch u), size,
    fun p v x found read => ?_, life, covered, trace, consolidations,
    fun called member => (sites called member).1⟩
  have same := kept p (Array.getElem?_eq_some_iff.mp found).1
  simp only [effectiveAt, found, read, Option.map_some, Option.getD_some] at same
  exact UInt64.toNat_inj.mp same

/-- From PQ, the pass of the registry updates over the entries makes the exit calls. -/
private theorem ejects_run {f : Fork} {electra : .pectra ≤ f} (pq : .pq ≤ f)
    {w t : BeaconState preset f} {indices : List Nat} (indexable : w.RegistryIndexable)
    (ok : indices.foldlM (updateRegistryEntryElectra config 0) w = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config), EjectRun electra w t calls := by
  refine foldlM_ok_invariant (fun u => ∃ calls : List (IndexedDepartureCall preset config),
      EjectRun electra w u calls) (fun u index t held step => ?_) ⟨[], .refl electra w⟩ ok
  obtain ⟨calls, run⟩ := held
  obtain ⟨more, next⟩ := eject_step pq
    (by unfold BeaconState.RegistryIndexable; rw [run.size]; exact indexable) step
  exact ⟨_, run.trans pq next⟩

/-! ## Frames of the epoch -/

/-- A step that keeps the records, the registry, the slot and both departure queues. -/
private def Frame {f : Fork} (electra : .pectra ≤ f) (a b : BeaconState preset f) : Prop :=
  b.attesterRecords = a.attesterRecords ∧ b.validators = a.validators ∧ b.slot = a.slot ∧
    departureQueues electra b = departureQueues electra a

private theorem Frame.trans {f : Fork} {electra : .pectra ≤ f} {a b c : BeaconState preset f}
    (one : Frame electra a b) (two : Frame electra b c) : Frame electra a c :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.trans one.2.2.2⟩

/-- From PQ, every stage but four keeps the records, the registry, the slot and both queues. -/
private theorem frame_of_action {f : Fork} (electra : .pectra ≤ f) (pq : .pq ≤ f)
    {stage : EpochStage} {a b : BeaconState preset f}
    (computed : EpochStage.action config checks stage a = .ok b)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits ∧ stage ≠ .pendingConsolidations ∧
      stage ≠ .effectiveBalances) (seats : stage ≠ .seats := by decide) : Frame electra a b := by
  have edge := EpochStage.action_cases.mp computed
  obtain ⟨records', validators, slot, -⟩ := edge.attesterRecords other seats
  exact ⟨records', validators, slot, queues_epochStage electra pq edge ⟨other.1, other.2.1⟩⟩

/-- A frame keeps the total active balance. -/
private theorem Frame.total {f : Fork} {electra : .pectra ≤ f} (pq : .pq ≤ f)
    {a b : BeaconState preset f} (frame : Frame electra a b) :
    getTotalActiveBalance b = getTotalActiveBalance a := by
  have same : records b pq = records a pq := by simp only [records, frame.1]
  refine total_eq_of_agree pq frame.2.2.1 (same ▸ .refl _ _)
    (fun p => by simp only [isActiveAt, frame.2.1]) fun p v found => ⟨v, ?_, rfl⟩
  rw [frame.2.1]
  exact found

/-- The effective balances read only the registry. -/
private theorem effectiveAtIndex_of_validators {f : Fork} {a b : BeaconState preset f}
    (same : b.validators = a.validators) : effectiveAtIndex b = effectiveAtIndex a := by
  funext j
  unfold EthLib.Consensus.effectiveAtIndex
  rw [same]

/-- Equal departure queues have equal fields. -/
private theorem queue_fields {f : Fork} {electra : .pectra ≤ f} {a b : BeaconState preset f}
    (same : departureQueues electra b = departureQueues electra a) :
    b.earliestExitEpoch electra = a.earliestExitEpoch electra ∧
      b.exitBalanceToConsume electra = a.exitBalanceToConsume electra ∧
      b.earliestConsolidationEpoch electra = a.earliestConsolidationEpoch electra ∧
      b.consolidationBalanceToConsume electra = a.consolidationBalanceToConsume electra :=
  ⟨congrArg Prod.fst same, congrArg (fun q => q.2.1) same, congrArg (fun q => q.2.2.1) same,
    congrArg (fun q => q.2.2.2.1) same⟩

/-- Equal records cover no handover. -/
private theorem cover_of_records {f : Fork} {a b : BeaconState preset f}
    (ref : ValidatorIndex → Gwei) (same : b.attesterRecords = a.attesterRecords) :
    HandoverCover (config := config) ref a b [] :=
  .of_records ref fun _ _ v => by
    rw [getAttesterRecord?_eq_find, getAttesterRecord?_eq_find]
    simp only [records, same]

/-! ## The prune -/

/-- With unique records, the prune keeps the total active balance.

It removes only records that end by the previous epoch, or whose validator exits by then. -/
private theorem prune_total {f : Fork} {pq : .pq ≤ f} {a b : BeaconState preset f}
    (unique : a.AttesterRecordsUnique) (pruned : pruneAttesterRecords a pq = .ok b) :
    getTotalActiveBalance b = getTotalActiveBalance a := by
  obtain ⟨-, -, -, slot, validators⟩ := pruneAttesterRecords_records pruned
  have active : ∀ p, isActiveAt b (getCurrentEpoch a) p = isActiveAt a (getCurrentEpoch a) p :=
    fun p => by simp only [isActiveAt, validators]
  refine getTotalActiveBalance_eq_of_attesting pq slot (fun i => ?_) (fun i _ => ?_)
  · apply Bool.eq_iff_iff.mpr
    rw [isAttestingValidator_iff, isAttestingValidator_iff, active]
    by_cases act : isActiveAt a (getCurrentEpoch a) i.toNat = true
    case neg => simp [act]
    simp only [act, and_true]
    obtain ⟨v, read, activeV⟩ := isActiveAt_eq_true_iff.mp act
    have exits : getCurrentEpoch a < v.exitEpoch := by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeV
      exact activeV.2
    exact prune_recordAt unique pruned (getPreviousEpoch_le a) read exits
  · simp only [balanceAt, validators]

/-- With unique records, the prune covers no handover: a record it keeps is unchanged. -/
private theorem prune_cover {f : Fork} {pq : .pq ≤ f} {a b : BeaconState preset f}
    (ref : ValidatorIndex → Gwei) (unique : a.AttesterRecordsUnique)
    (pruned : pruneAttesterRecords a pq = .ok b) :
    HandoverCover (config := config) ref a b [] := by
  obtain ⟨sub, -, -, -, -⟩ := pruneAttesterRecords_records pruned
  intro aPq bPq v next found finite different
  rw [getAttesterRecord?_eq_find] at found different
  have sub' : (records b bPq).Sublist (records a aPq) := sub
  have named : next.validatorIndex = v := by simpa using List.find?_some found
  subst named
  have kept : (records a aPq).find? (·.validatorIndex == next.validatorIndex) = some next :=
    find?_of_unique (unique aPq) (sub'.subset (List.mem_of_find?_eq_some found))
  rw [kept] at different
  exact absurd rfl different

/-! ## The epoch -/

/-- From PQ, an epoch's exits and handovers each have their call, at the churn of its input.

Ejections call the exit queue.

Seat updates and top-ups book the consolidation queue, and cover each handover.

Every other exit is at the current epoch. -/
private theorem epoch_seats_pq {fork : Fork} {s t : BeaconState preset fork} (pq : .pq ≤ fork)
    (indexable : s.RegistryIndexable) (wellFormed : RecordsWellFormed config s pq)
    (ok : processEpoch config checks s = .ok t) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      PqCoverage (getCurrentEpoch s).toNat s t (exits ++ consolidations) ∧
      HandoverCover (effectiveAtIndex s) s t consolidations ∧
      DepartureQueueTrace (s.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (s.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
        (t.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (t.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (s.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (consolidations.map (·.call))
        (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (t.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      (∀ called ∈ exits, exitChurnLimit config s = .ok called.call.rate) ∧
      (∀ called ∈ consolidations, getConsolidationChurnLimit config s = .ok called.call.rate) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨justified, scored, rewarded, reserved, registered, slashed, reset, deposited,
    consolidated, settled, balanced, justifiedOk, scoredOk, rewardedOk, reservedOk, registeredOk,
    slashedOk, resetOk, depositedOk, consolidatedOk, settledOk, balancedOk, rest⟩ :=
    (processEpoch_trace ok).through_effectiveBalances
  -- The four stages before the registry updates, and the two after them, are frames.
  have head : Frame electra s reserved :=
    (((frame_of_action electra pq justifiedOk (by decide)).trans
      (frame_of_action electra pq scoredOk (by decide))).trans
      (frame_of_action electra pq rewardedOk (by decide))).trans
      (frame_of_action electra pq reservedOk (by decide))
  have middle : Frame electra registered reset :=
    (frame_of_action electra pq slashedOk (by decide)).trans
      (frame_of_action electra pq resetOk (by decide))
  -- The stages after the pending deposits keep the records, the exits and both queues.
  have tail : RecordsQuietStep deposited t ∧
      departureQueues electra t = departureQueues electra deposited := by
    have step : ∀ (k : EpochStage) {a b : BeaconState preset fork}, k ≠ .registry →
        k ≠ .pendingDeposits → EpochStage.action config checks k a = .ok b →
        RecordsQuietStep a b ∧ departureQueues electra b = departureQueues electra a :=
      fun k {_ _} one two computed => by
        have edge := EpochStage.action_cases.mp computed
        exact ⟨edge.quietStep ⟨one, two⟩, queues_epochStage electra pq edge ⟨one, two⟩⟩
    have last := rest.transport (fun a b => RecordsQuietStep a b ∧
        departureQueues electra b = departureQueues electra a) (fun a => ⟨.refl a, rfl⟩)
      (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩)
      (fun k member _ _ computed => step k (by rintro rfl; simp at member)
        (by rintro rfl; simp at member) computed)
    have one := step _ (by decide) (by decide) consolidatedOk
    have two := step _ (by decide) (by decide) settledOk
    have three := step _ (by decide) (by decide) balancedOk
    exact ⟨one.1.trans (two.1.trans (three.1.trans last.1)),
      last.2.trans (three.2.trans (two.2.trans one.2))⟩
  -- The registry updates: the prune, the ejections, the seats and the unseated entrants.
  obtain ⟨pruned, ejected, seated, pruneOk, passOk, seatOk, exitOk⟩ :=
    processRegistryUpdates_ok_of_pq pq (EpochStage.action_cases.mp registeredOk)
  obtain ⟨sub, -, -, prunedSlot, prunedValidators⟩ := pruneAttesterRecords_records pruneOk
  have prunedQueues : departureQueues electra pruned = departureQueues electra reserved := by
    obtain ⟨_, prunedEq⟩ := pruneAttesterRecords_eq pruneOk
    rw [prunedEq]
    rfl
  have uniqueReserved : reserved.AttesterRecordsUnique := fun pq' => by
    unfold getAttesterIndices
    rw [head.1]
    exact wellFormed.unique pq'
  have prunedData : pruned.validators.data = s.validators.data := by
    rw [prunedValidators, head.2.1]
  obtain ⟨exits, eject⟩ := ejects_run (electra := electra) pq
    (by unfold BeaconState.RegistryIndexable; rw [prunedData]; exact indexable) passOk
  have sizeEq : ejected.validators.data.size = s.validators.data.size := by
    rw [eject.size, prunedData]
  -- Every record names an activated validator, so a newcomer has no record.
  have activated : ∀ r ∈ records ejected pq, ∃ v,
      ejected.validators.data[r.validatorIndex.toNat]? = some v ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro r member
    have member : r ∈ records pruned pq := by
      rwa [show records ejected pq = records pruned pq by simp only [records, eject.marks.1]]
        at member
    have member : r ∈ records s pq := by
      have := sub.subset member
      rwa [show records reserved pq = records s pq by simp only [records, head.1]] at this
    obtain ⟨v, read, notFar⟩ := wellFormed.activated r member
    obtain ⟨x, read', same⟩ := eject.marks.2.2 _ v (by rw [prunedData]; exact read)
    exact ⟨x, read', same ▸ notFar⟩
  obtain ⟨seats, seatRun⟩ := seats_run (electra := electra) activated
    (by rw [sizeEq]; exact indexable) seatOk
  obtain ⟨uRecords, uSlot, uQueues, uEffective, uExit⟩ := unseated_frame electra exitOk
  -- The pending deposits.
  have depositsOk : processPendingDepositsAtFork config checks reset electra = .ok deposited := by
    simpa only [EpochStage.Edge, electra, ↓reduceDIte] using
      EpochStage.action_cases.mp depositedOk
  obtain ⟨tops, depositRun⟩ := deposits_run pq depositsOk
  -- The totals at the call sites are the total of the epoch's input.
  have totalPruned : getTotalActiveBalance pruned = getTotalActiveBalance s :=
    (prune_total uniqueReserved pruneOk).trans (head.total pq)
  have totalEjected : getTotalActiveBalance ejected = getTotalActiveBalance s :=
    (eject.total pq).trans totalPruned
  have totalReset : getTotalActiveBalance reset = getTotalActiveBalance s :=
    EpochTrace.totalActive_eq_of_pq (pq := pq)
      ⟨wellFormed.unique, fun r member => by
        obtain ⟨v, read, notFar⟩ := wellFormed.activated r member
        exact ⟨v, read, fun far => absurd far notFar⟩⟩ indexable
      ⟨[.pendingDeposits, .pendingConsolidations, .payments], rfl⟩
      (.cons justifiedOk (.cons scoredOk (.cons rewardedOk (.cons reservedOk
        (.cons registeredOk (.cons slashedOk (.cons resetOk .nil)))))))
  -- The effective balances at the seat writes are those of the epoch's input.
  have effectiveEjected : effectiveAtIndex ejected = effectiveAtIndex s := by
    rw [← effectiveAtIndex_of_validators (prunedValidators.trans head.2.1)]
    funext j
    unfold EthLib.Consensus.effectiveAtIndex
    cases found : pruned.validators.data[j.toNat]? with
    | none =>
      have none : ejected.validators.data[j.toNat]? = none := by
        apply Array.getElem?_eq_none_iff.mpr
        rw [eject.size]
        exact Array.getElem?_eq_none_iff.mp found
      rw [none]
    | some v =>
      obtain ⟨x, read, same⟩ := eject.read _ v found
      rw [read]
      simp only [Option.map_some, Option.getD_some, same]
  have effectiveSeated : effectiveAtIndex seated = effectiveAtIndex ejected :=
    processSeatUpdates_of_booked (fun a b => effectiveAtIndex b = effectiveAtIndex a)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun moved => effectiveAtIndex_moveToAttestingSet moved)
      (fun _ replace => effectiveAtIndex_replaceAttestingValidator replace) seatOk
  have effectiveReset : effectiveAtIndex reset = effectiveAtIndex s :=
    (effectiveAtIndex_of_validators middle.2.1).trans
      (uEffective.trans (effectiveSeated.trans effectiveEjected))
  have epochSeated : getCurrentEpoch seated = getCurrentEpoch s := by
    simp only [getCurrentEpoch, seatRun.slot, eject.marks.2.1, prunedSlot, head.2.2.1]
  -- The queues between the call sites.
  have start := queue_fields (prunedQueues.trans head.2.2.2)
  have consolidationsEjected := eject.consolidations
  have startEpoch : ejected.earliestConsolidationEpoch electra =
      s.earliestConsolidationEpoch electra :=
    (congrArg Prod.fst consolidationsEjected).trans start.2.2.1
  have startBalance : ejected.consolidationBalanceToConsume electra =
      s.consolidationBalanceToConsume electra :=
    (congrArg (fun q => q.2.1) consolidationsEjected).trans start.2.2.2
  have unseated := queue_fields uQueues
  have between := queue_fields middle.2.2.2
  have last := queue_fields tail.2
  refine ⟨exits, seats ++ tops, ?_, ?_, ?_, ?_, fun called member => ?_, fun called member => ?_⟩
  · -- Coverage: the ejections have their calls, and later exits are at the epoch.
    have covered : DepartureCoverage s ejected exits := fun i old next before =>
      eject.covered i old next (by rw [prunedData]; exact before)
    have unseatedExits := uExit
    rw [epochSeated] at unseatedExits
    have exitSteps : ExitStep (getCurrentEpoch s).toNat ejected t :=
      seatRun.keep.exitStep.trans (unseatedExits.trans
        ((ExitStep.of_exits fun p v found => ⟨v, by rw [middle.2.1]; exact found, rfl⟩).trans
        (depositRun.keep.exitStep.trans (ExitStep.of_exits fun p v found => by
          obtain ⟨w, read, -, exit⟩ := tail.1.validators p v found
          exact ⟨w, read, exit⟩))))
    exact (PqCoverage.of_exitStep covered (by rw [sizeEq]) exitSteps).mono (Nat.le_refl _)
      (List.subset_append_left _ _)
  · -- Handovers: only the seat writes end a first record.
    have handed := (((((((cover_of_records (config := config) (effectiveAtIndex s) head.1).append
      (prune_cover _ uniqueReserved pruneOk)).append (cover_of_records _ eject.marks.1)).append
      (seatRun.cover.mono (fun v => (congrFun effectiveEjected v).symm)
        (List.Subset.refl _))).append (cover_of_records _ uRecords)).append
      (cover_of_records _ middle.1)).append
      (depositRun.cover.mono (fun v => (congrFun effectiveReset v).symm)
        (List.Subset.refl _))).append (cover_of_records _ tail.1.records)
    exact handed.mono (fun _ => rfl) fun called member => by simpa using member
  · have trace := eject.trace
    rw [start.1, start.2.1] at trace
    rw [last.1, depositRun.exitEpoch, between.1, unseated.1, seatRun.exitEpoch, last.2.1,
      depositRun.exitBalance, between.2.1, unseated.2.1, seatRun.exitBalance]
    exact trace
  · have second := depositRun.trace
    rw [between.2.2.1, unseated.2.2.1, between.2.2.2, unseated.2.2.2] at second
    have trace := seatRun.trace.append second
    rw [startEpoch, startBalance, ← List.map_append] at trace
    rw [last.2.2.1, last.2.2.2]
    exact trace
  · exact (exitChurn_congr totalPruned).symm.trans (eject.rates called member)
  · rcases List.mem_append.mp member with early | late
    · exact (consolidationChurn_congr totalEjected).symm.trans (seatRun.rates called early)
    · exact (consolidationChurn_congr totalReset).symm.trans (depositRun.rates called late)

end EthLib.Consensus.DirectSafety
