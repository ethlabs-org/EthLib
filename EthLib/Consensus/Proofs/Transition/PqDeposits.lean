module

public import EthLib.Consensus.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
import Batteries.Data.UInt
import Mathlib.Data.List.Induction
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Time

/-! # PQ admission and handover properties

These laws apply to individual transitions. -/

public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

variable {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
  {amount perEpoch : Gwei} {forkEpoch epoch marker : Epoch} {path : Admission} {v : Validator}

/-- Neither admission path leaves eligibility unassigned under the preset's epoch bound. -/
theorem marker_lt_far (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (live : forkEpoch < FAR_FUTURE_EPOCH)
    (set : path.marker forkEpoch (getCurrentEpoch s) = .ok marker) : marker < FAR_FUTURE_EPOCH := by
  cases path with
  | newValidator => exact nextEpoch_lt_farFuture twoSlots set
  | fromReserve => cases set; exact live

/-- A marker after the fork cannot have been written by a reserve admission. -/
theorem marker_after_fork (set : path.marker forkEpoch epoch = .ok marker)
    (later : forkEpoch < marker) :
    path = .newValidator := by
  cases path with
  | newValidator => rfl
  | fromReserve => cases set; exact False.elim ((UInt64.lt_irrefl _) later)

/-- Exit-withdrawable order gives reserve membership for an unscheduled validator. -/
theorem reserve_of_unscheduled (current : epoch < FAR_FUTURE_EPOCH)
    (eligible : v.activationEligibilityEpoch < FAR_FUTURE_EPOCH)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH)
    (unexiting : v.exitEpoch = FAR_FUTURE_EPOCH) (ordered : v.exitEpoch ≤ v.withdrawableEpoch) :
    reserve forkEpoch v epoch = true := by
  have far : v.withdrawableEpoch = FAR_FUTURE_EPOCH := by
    rw [unexiting, UInt64.le_iff_toNat_le] at ordered
    apply UInt64.toNat_inj.mp
    have := v.withdrawableEpoch.toNat_lt
    change 2 ^ 64 - 1 ≤ _ at ordered
    change _ = 2 ^ 64 - 1
    omega
  simp [reserve, replaced, pending, EthLib.Consensus.hasSeatValidator, isReserveValidator,
    unexiting, far, current, UInt64.not_le.mpr current,
    UInt64.not_lt.mpr (UInt64.le_of_lt eligible)]

/-- A validator with an assigned exit cannot return through refill. -/
theorem no_refill_of_exit (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    refillCandidate forkEpoch s v = false := by
  simp [refillCandidate, isRefillCandidate, exited]

/-- No target means no churn is booked and the registry is unchanged. -/
theorem replaceSmallest_no_target
    (empty : replacementTarget s.validators.data (getCurrentEpoch s) amount = none) :
    replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (s, false) := by
  simp [replaceSmallest, empty, pure, Except.pure]

/-- Moving to active preserves eligibility except when restoring a replaced validator. -/
theorem moveToActiveValidator_entry
    (booked : moveToActiveValidator perEpoch s electra index amount forkEpoch = .ok (t, epoch)) :
    ∃ before entered, getValidator s index = .ok before ∧ getValidator t index = .ok entered ∧
      entered.activationEpoch = epoch ∧ entered.activationEligibilityEpoch =
        (if replaced before then forkEpoch else before.activationEligibilityEpoch) ∧
      t.validatorPqRegistrations = s.validatorPqRegistrations ∧
      (forkEpoch ≤ getCurrentEpoch s → forkEpoch < epoch) := by
  simp only [moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at booked
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, before, found, _, set, rfl, rfl⟩ := booked
  refine ⟨before, _, found, getValidator_setValidator_self set, rfl, rfl, ?_, ?_⟩
  · obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl
  intro started
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queued).1
  change forkEpoch < atEpoch
  rw [UInt64.lt_iff_toNat_lt]
  rw [UInt64.le_iff_toNat_le] at started later
  rw [UInt64.toNat_max] at later
  omega

/- Read back the validator written by the scheduler. -/
private theorem schedule_entry
    (booked : schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    ∃ before entered, getValidator s index = .ok before ∧ getValidator t index = .ok entered ∧
      entered.activationEpoch = epoch ∧ t.validatorPqRegistrations = s.validatorPqRegistrations ∧
      (forkEpoch ≤ getCurrentEpoch s → forkEpoch < epoch) ∧
      ((path = .fromReserve → refillCandidate forkEpoch s before = true) →
        path.marker forkEpoch (getCurrentEpoch s) = .ok entered.activationEligibilityEpoch) := by
  unfold schedule at booked
  obtain ⟨⟨mid, a⟩, moved, booked⟩ := bind_ok_iff.mp booked
  obtain ⟨before, entered, found, read, assigned, markerEq, regs, later⟩ :=
    moveToActiveValidator_entry moved
  cases path with
  | fromReserve =>
    cases booked
    refine ⟨_, _, found, read, assigned, regs, later, ?_⟩
    intro candidate
    have eligible := candidate rfl
    by_cases old : replaced before = true
    · simp [Admission.marker, markerEq, old]
    · simp [refillCandidate, old, isRefillCandidate] at eligible
      simp [Admission.marker, markerEq, old]; grind
  | newValidator =>
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at booked
    obtain ⟨v, atIndex, m, marked, _, set, rfl, rfl⟩ := booked
    rw [read] at atIndex
    cases atIndex
    refine ⟨_, _, found, getValidator_setValidator_self set, assigned, ?_, later, fun _ => marked⟩
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact regs

/-- Even a replacement booked in the fork epoch takes effect after the fork. -/
theorem schedule_after_fork (started : forkEpoch ≤ getCurrentEpoch s)
    (booked : schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    forkEpoch < epoch := by
  obtain ⟨_, _, _, _, _, _, later, _⟩ := schedule_entry booked
  exact later started

/-- For a reserve caller the candidate guard matters: otherwise a non-replaced validator
whose eligibility is `FAR_FUTURE_EPOCH` would keep that unassigned value. -/
theorem scheduled_eligibility (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (live : forkEpoch < FAR_FUTURE_EPOCH)
    (found : getValidator s index = .ok v)
    (candidate : path = .fromReserve → refillCandidate forkEpoch s v = true)
    (booked : schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    ∃ entered, getValidator t index = .ok entered ∧ entered.activationEpoch = epoch ∧
      entered.activationEligibilityEpoch < FAR_FUTURE_EPOCH ∧
      (forkEpoch < entered.activationEligibilityEpoch → path = .newValidator) := by
  obtain ⟨before, entered, read, final, assigned, _, _, markerEq⟩ := schedule_entry booked
  rw [found] at read
  cases read
  have marked := markerEq candidate
  exact ⟨entered, final, assigned, marker_lt_far twoSlots live marked, marker_after_fork marked⟩

/-- Neither scheduling path writes registrations. -/
theorem schedule_registrations
    (booked : schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  obtain ⟨_, _, _, _, _, regs, _⟩ := schedule_entry booked
  exact regs

/-- Replacement preserves registration key uniqueness because the entire list is unchanged. -/
theorem replaceSmallest_registrations {won : Bool}
    (step : replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (t, won)) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  unfold replaceSmallest at step
  split at step
  · cases step; rfl
  split at step
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at step
    obtain ⟨⟨mid, atEpoch⟩, booked, _, set, rfl, _⟩ := step
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact schedule_registrations (t := mid) booked
  · cases step; rfl

/-- Replaced validators bypass the reserve exit even during their reserve interval. -/
theorem initiateReserveExit_replaced (found : getValidator s index = .ok v)
    (old : replaced v = true) :
    initiateReserveExit forkEpoch s index = .ok (s, false) := by
  simp [initiateReserveExit, found, old, bind, Except.bind, pure, Except.pure]

/-- Any finite future activation rejects the fast exit, regardless of how far ahead it is. -/
theorem initiateReserveExit_scheduled (found : getValidator s index = .ok v)
    (future : getCurrentEpoch s < v.activationEpoch)
    (assigned : v.activationEpoch < FAR_FUTURE_EPOCH) :
    initiateReserveExit forkEpoch s index = .ok (s, false) := by
  by_cases old : replaced v = true
  · exact initiateReserveExit_replaced found old
  have kept : ¬ v.activationEpoch < v.activationEligibilityEpoch := by simpa [replaced] using old
  by_cases exited : v.exitEpoch ≤ getCurrentEpoch s
  · simp only [initiateReserveExit, found, reserve, old, isReserveValidator,
      UInt64.not_le.mpr future, UInt64.not_lt.mpr exited,
      bind, Except.bind, pure, Except.pure]
    simp
  · simp [initiateReserveExit, found, hasSeatValidator, EthLib.Consensus.hasSeatValidator,
      exited, kept, UInt64.ne_of_lt assigned, bind, Except.bind, pure, Except.pure]

private theorem booked_gt_target {validators : Array Validator} {i : Nat}
    (chosen : replacementTarget validators epoch amount = some (v, i)) :
    v.effectiveBalance < amount := by
  unfold replacementTarget at chosen
  generalize getSmallestActiveValidatorIndex validators epoch = target at chosen
  cases target with
  | none => cases chosen
  | some target =>
    change (if target.1.effectiveBalance < amount then some target else none) = some (v, i)
      at chosen
    split at chosen
    · cases chosen; assumption
    · cases chosen

/-- A successful replacement books strictly more than the outgoing validator's effective balance. -/
theorem replaceSmallest_target
    (won : replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (t, true)) :
    ∃ old i, replacementTarget s.validators.data (getCurrentEpoch s) amount = some (old, i) ∧
      old.effectiveBalance < amount := by
  unfold replaceSmallest at won
  split at won
  · cases won
  split at won
  · exact ⟨_, _, ‹_ = some _›, booked_gt_target ‹_ = some _›⟩
  · cases won

/-- On success, the old signer's eligibility is set to the epoch booked for the entrant. -/
theorem replaceSmallest_handover
    (won : replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (t, true)) :
    ∃ old i mid activation entrant,
      replacementTarget s.validators.data (getCurrentEpoch s) amount = some (old, i) ∧
      old.effectiveBalance < amount ∧
      schedule perEpoch s electra index amount path forkEpoch = .ok (mid, activation) ∧
      getValidator mid index = .ok entrant ∧ entrant.activationEpoch = activation ∧
      mid.setValidatorAt i { old with activationEligibilityEpoch := activation } = .ok t := by
  unfold replaceSmallest at won
  split at won
  · cases won
  split at won
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at won
    obtain ⟨⟨mid, a⟩, scheduled, _, set, rfl, _⟩ := won
    obtain ⟨_, v, _, atIndex, assigned, _⟩ := schedule_entry scheduled
    exact ⟨_, _, mid, a, v, ‹_ = some _›, booked_gt_target ‹_ = some _›, scheduled,
      atIndex, assigned, set⟩
  · cases won

/-- The fast exit writes the same next epoch in both fields and changes nothing else. -/
theorem initiateReserveExit_success
    (step : initiateReserveExit forkEpoch s index = .ok (t, true)) :
    ∃ v next, getValidator s index = .ok v ∧ addChecked (getCurrentEpoch s) 1 = .ok next ∧
      s.setValidator index { v with exitEpoch := next, withdrawableEpoch := next } = .ok t := by
  unfold initiateReserveExit at step
  obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
  dsimp only at step
  split at step
  · simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at step
    obtain ⟨next, nextOk, _, set, rfl, _⟩ := step
    exact ⟨v, next, found, nextOk, set⟩
  · cases step

/-- An unexiting replaced signer's effective balance cannot increase at an update. -/
theorem replaced_update_le {balance result : Gwei} (old : replaced v = true)
    (unexiting : v.exitEpoch = FAR_FUTURE_EPOCH)
    (updated : updatedEffectiveBalance preset (effectiveBalanceCap preset v) balance
      v.effectiveBalance = .ok result) :
    result ≤ v.effectiveBalance := by
  simp [effectiveBalanceCap, old, unexiting] at updated
  exact updatedEffectiveBalance_le_largest (UInt64.le_refl _) updated

/-- A validator's balance from booking, counting charged deposits, rewards and other inflows. -/
inductive CreditPath (initial : Nat) : Nat → Nat → Nat → Nat → Prop where
  | booking : CreditPath initial initial 0 0 0
  | step {before deposits rewards other} (prior : CreditPath initial before deposits rewards other)
      (deposit reward inflow debit : Nat) :
      CreditPath initial (before + deposit + reward + inflow - debit)
        (deposits + deposit) (rewards + reward) (other + inflow)

private theorem CreditPath.bound {initial balance deposits rewards other : Nat}
    (path : CreditPath initial balance deposits rewards other) :
    balance ≤ initial + deposits + rewards + other := by
  induction path with
  | booking => omega
  | step _ _ _ _ _ ih => omega

/-- The updated balance is bounded by the bid, its rounding residue, credits and hysteresis. -/
theorem entrant_update_budget {preset : Preset} {initial cap current old limit result : Gwei}
    {deposits rewards other : Nat} (oldCap : old ≤ cap) (capBound : limit ≤ cap)
    (credits : CreditPath initial.toNat current.toNat deposits rewards other)
    (update : updatedEffectiveBalance preset limit current old = .ok result) :
    result.toNat ≤ (min (roundToIncrement preset initial) cap).toNat +
      initial.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat + deposits + rewards + other +
      preset.downwardBand := by
  have credited := credits.bound
  have byBalance := updatedEffectiveBalance_le_add update
  have byCap : result ≤ cap := by
    rcases updatedEffectiveBalance_eq_or_le update with rfl | ⟨_, h⟩
    · exact oldCap
    · exact UInt64.le_trans h capBound
  rw [UInt64.min_def]
  split
  · rw [toNat_roundToIncrement]
    have := Nat.mod_le initial.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    omega
  · have := UInt64.le_iff_toNat_le.mp byCap
    omega

/-- The fast exit succeeds when its three guards pass and the next epoch is representable. -/
theorem initiateReserveExit_of_guards (found : getValidator s index = .ok v)
    (member : reserve forkEpoch v (getCurrentEpoch s) = true)
    (noSeat : hasSeatValidator v (getCurrentEpoch s) = false) (old : replaced v = false)
    (nextOk : addChecked (getCurrentEpoch s) 1 = .ok epoch) :
    ∃ t, initiateReserveExit forkEpoch s index = .ok (t, true) := by
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  simp [initiateReserveExit, found, member, noSeat, old, liftArith, nextOk,
    Except.mapError, bind, Except.bind, BeaconState.setValidator, inside, pure, Except.pure]

/-- Refill selects exactly as many candidates as there are open seats, or all if fewer exist. -/
theorem refillEntries_length (config : Config) :
    let entries := s.validators.data.toList.zipIdx
    let seats := entries.countP fun e => hasSeatValidator e.1 (getCurrentEpoch s)
    let candidates := entries.filter fun e => refillCandidate config.PQ_FORK_EPOCH s e.1 &&
      preset.MIN_ACTIVATION_BALANCE ≤ e.1.effectiveBalance
    (refillEntries config s).length = min (config.MAX_ACTIVE_VALIDATORS.toNat - seats)
      candidates.length := by
  dsimp only [refillEntries]
  split <;> rename_i h
  · simp [Nat.sub_eq_zero_of_le h]
  · simp

/-- Refill processes larger balances first, with lower indices first for equal balances. -/
theorem refillEntries_order (config : Config) : (refillEntries config s).Pairwise fun a b =>
    b.1.effectiveBalance < a.1.effectiveBalance ∨
      a.1.effectiveBalance = b.1.effectiveBalance ∧ a.2 ≤ b.2 := by
  let cmp (a b : Validator × Nat) : Bool := if a.1.effectiveBalance == b.1.effectiveBalance
    then decide (a.2 ≤ b.2) else decide (b.1.effectiveBalance < a.1.effectiveBalance)
  have iff (a b : Validator × Nat) : cmp a b = true ↔ b.1.effectiveBalance < a.1.effectiveBalance ∨
      a.1.effectiveBalance = b.1.effectiveBalance ∧ a.2 ≤ b.2 := by
    by_cases h : a.1.effectiveBalance = b.1.effectiveBalance <;> simp [cmp, h]
  dsimp only [refillEntries]
  split
  · exact .nil
  apply List.Pairwise.sublist (List.take_sublist ..)
  apply List.Pairwise.imp (fun h => (iff _ _).mp h)
  apply List.pairwise_mergeSort (le := cmp)
  · intro a b c ab bc
    simp only [iff] at *
    rcases ab with ab | ⟨ab, ij⟩ <;> rcases bc with bc | ⟨bc, jk⟩ <;> grind
  · intro a b
    simp only [Bool.or_eq_true, iff]
    grind

/-- The selected signer is eligible, has minimum balance, and wins equal balances by index. -/
theorem replacementTarget_best {vs : Array Validator} {i : Nat}
    (chosen : replacementTarget vs epoch amount = some (v, i)) :
    vs[i]? = some v ∧ replaceable epoch v = true ∧
      ∀ w j, vs[j]? = some w → replaceable epoch w = true →
        v.effectiveBalance < w.effectiveBalance ∨
          v.effectiveBalance = w.effectiveBalance ∧ j ≤ i := by
  unfold replacementTarget at chosen
  let step (best : Option (Validator × Nat)) (entry : Validator × Nat) :=
    if replaceable epoch entry.1 then match best with
      | none => some entry
      | some (old, _) =>
        if entry.1.effectiveBalance ≤ old.effectiveBalance then some entry else best
    else best
  have inv (xs : List Validator) : match xs.zipIdx.foldl step none with
    | none => ∀ w j, (w, j) ∈ xs.zipIdx → replaceable epoch w ≠ true
    | some (a, k) => (a, k) ∈ xs.zipIdx ∧ replaceable epoch a = true ∧
        ∀ w j, (w, j) ∈ xs.zipIdx → replaceable epoch w = true →
          a.effectiveBalance < w.effectiveBalance ∨
            a.effectiveBalance = w.effectiveBalance ∧ j ≤ k := by
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs b ih =>
      simp only [List.zipIdx_append, Nat.zero_add, List.zipIdx_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton]
      have bound {w j} (h : (w, j) ∈ xs.zipIdx) : j < xs.length :=
        List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp h) |>.1
      cases h : xs.zipIdx.foldl step none with
      | none =>
        rw [h] at ih
        dsimp only at ih
        by_cases eligible : replaceable epoch b = true <;> simp [step, eligible] <;> grind only
      | some p =>
        obtain ⟨a, k⟩ := p
        rw [h] at ih
        dsimp only at ih
        obtain ⟨mem, ok, optimal⟩ := ih
        by_cases eligible : replaceable epoch b = true <;>
          by_cases cheaper : b.effectiveBalance ≤ a.effectiveBalance <;>
          simp only [step, eligible, cheaper, ite_true, ite_false] <;> grind only
  have best := inv vs.toList
  change ((vs.toList.zipIdx.foldl step none).bind fun p =>
    if p.1.effectiveBalance < amount then some p else none) = some (v, i) at chosen
  cases h : vs.toList.zipIdx.foldl step none with
  | none => rw [show vs.toList.zipIdx.foldl _ none = none from h] at chosen; cases chosen
  | some p =>
    obtain ⟨a, k⟩ := p
    rw [show vs.toList.zipIdx.foldl _ none = some (a, k) from h] at chosen
    change (if a.effectiveBalance < amount then some (a, k) else none) = some (v, i) at chosen
    split at chosen <;> cases chosen
    rw [h] at best
    simpa [List.mk_mem_zipIdx_iff_getElem?] using best

/-- Neither a fresh validator nor a returning refill candidate is an eligible target. -/
theorem entrant_not_replaceable (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (caller : v.activationEpoch = FAR_FUTURE_EPOCH ∨ refillCandidate forkEpoch s v = true) :
    replaceable (getCurrentEpoch s) v = false := by
  by_cases old : replaced v = true
  · simp [replaceable, old]
  have fresh : v.activationEpoch = FAR_FUTURE_EPOCH := by
    rcases caller with h | h
    · exact h
    · simp [refillCandidate, old, isRefillCandidate, isEligibleForActivation] at h
      grind
  have late : ¬ FAR_FUTURE_EPOCH ≤ getCurrentEpoch s := by grind
  simp [replaceable, active, isActiveValidator, fresh, late]

private theorem replacement_entry (found : getValidator s index = .ok v)
    (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (caller : v.activationEpoch = FAR_FUTURE_EPOCH ∨ refillCandidate forkEpoch s v = true)
    (won : replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (t, true)) :
    ∃ mid activation entrant,
      schedule perEpoch s electra index amount path forkEpoch = .ok (mid, activation) ∧
      getValidator t index = .ok entrant ∧ getValidator mid index = .ok entrant ∧
      entrant.activationEpoch = activation := by
  obtain ⟨old, i, mid, activation, entrant, chosen, _, scheduled, atIndex, assigned, set⟩ :=
    replaceSmallest_handover won
  obtain ⟨target, eligible, _⟩ := replacementTarget_best chosen
  have distinct : i ≠ index.toNat := by
    rintro rfl
    rw [getValidator_eq_ok_iff.mp found] at target
    cases target
    rw [entrant_not_replaceable live caller] at eligible
    cases eligible
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨mid, activation, entrant, scheduled, ?_, atIndex, assigned⟩
  simpa [getValidator, BeaconState.putValidator, distinct, Ne.symm distinct] using atIndex

/-- The outgoing write leaves the entrant activated at the booked epoch. -/
theorem replaceSmallest_entrant_final (found : getValidator s index = .ok v)
    (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (caller : v.activationEpoch = FAR_FUTURE_EPOCH ∨ refillCandidate forkEpoch s v = true)
    (won : replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (t, true)) :
    ∃ mid activation entrant,
      schedule perEpoch s electra index amount path forkEpoch = .ok (mid, activation) ∧
      getValidator t index = .ok entrant ∧ entrant.activationEpoch = activation := by
  obtain ⟨m, a, w, booked, final, _, epochEq⟩ := replacement_entry found live caller won
  exact ⟨m, a, w, booked, final, epochEq⟩

/-- Admission of a newly appended validator leaves its next-epoch marker in the final registry. -/
theorem replaceSmallest_new_marker (found : getValidator s index = .ok v)
    (fresh : v.activationEpoch = FAR_FUTURE_EPOCH) (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (won : replaceSmallest perEpoch s electra index amount .newValidator forkEpoch = .ok (t, true)) :
    ∃ entered, getValidator t index = .ok entered ∧
      addChecked (getCurrentEpoch s) 1 = .ok entered.activationEligibilityEpoch := by
  obtain ⟨_, _, entered, booked, final, read, _⟩ := replacement_entry found live (.inl fresh) won
  obtain ⟨_, _, _, read', _, _, _, marker⟩ := schedule_entry booked
  rw [read] at read'
  cases read'
  exact ⟨entered, final, marker nofun⟩

/-- Moving one validator to active preserves every index and exit epoch. Only the moved index
can change activation, and a returning candidate with assigned activation must be replaced. -/
theorem moveToActiveValidator_frame
    (moved : moveToActiveValidator perEpoch s electra index amount forkEpoch = .ok (t, epoch)) :
    t.validators.data.size = s.validators.data.size ∧
      ∀ i old, s.validators.data[i]? = some old → ∃ next, t.validators.data[i]? = some next ∧
        next.exitEpoch = old.exitEpoch ∧ (next.activationEpoch ≠ old.activationEpoch →
          i = index.toNat ∧ next.activationEpoch = epoch ∧
          (refillCandidate forkEpoch s old = true → old.activationEpoch ≠ FAR_FUTURE_EPOCH →
            replaced old = true)) := by
  simp only [moveToActiveValidator, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at moved
  obtain ⟨_, _, ⟨_, _⟩, _, before, found, _, set, rfl, rfl⟩ := moved
  have read : s.validators.data[index.toNat]? = some before := getValidator_eq_ok_iff.mp found
  obtain ⟨_, rfl⟩ := setValidator_ok set
  constructor
  · simp [BeaconState.putValidator]
  intro i old atIndex
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set]
  by_cases same : index.toNat = i
  · subst i
    rw [atIndex] at read
    cases read
    simp only [ite_true, Option.some.injEq, exists_eq_left', true_and]
    intro _ candidate assigned
    by_contra notOld
    simp [refillCandidate, notOld, isRefillCandidate, isEligibleForActivation, assigned] at candidate
  · simp [same, Ne.symm same, atIndex]

/-- A successful booking leaves the refill predicate unchanged at every other registry index. -/
theorem moveToActiveValidator_other (other : i ≠ index.toNat)
    (moved : moveToActiveValidator perEpoch s electra index amount forkEpoch = .ok (t, epoch)) :
    t.validators.data[i]? = s.validators.data[i]? ∧
      ∀ w, refillCandidate forkEpoch t w = refillCandidate forkEpoch s w := by
  simp only [moveToActiveValidator, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at moved
  obtain ⟨_, _, ⟨_, _⟩, _, _, _, _, set, rfl, rfl⟩ := moved
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact ⟨by simp [BeaconState.putValidator, Ne.symm other], fun _ => rfl⟩

/-- Refill reaches each selected validator with the same record and with its guard still true. -/
theorem refill_candidate_at_visit (config : Config) {i : Nat} {before : BeaconState preset fork}
    (visit : FoldVisits (fun s (w, j) => do
      let index ← liftArith (ofNatChecked j)
      return (← moveToActiveValidator perEpoch s electra index w.effectiveBalance
        config.PQ_FORK_EPOCH).1) s (refillEntries config s) before (v, i)) :
    before.validators.data[i]? = some v ∧ refillCandidate config.PQ_FORK_EPOCH before v = true := by
  obtain ⟨pre, post, order, folded⟩ := visit
  have member : (v, i) ∈ refillEntries config s := by simp [order]
  have unique : ((refillEntries config s).map Prod.snd).Nodup := by
    dsimp only [refillEntries]
    split
    · exact .nil
    apply List.Nodup.sublist ((List.take_sublist ..).map Prod.snd)
    apply ((List.mergeSort_perm _ _).map Prod.snd).nodup_iff.mpr
    apply List.Nodup.sublist ((List.filter_sublist ..).map Prod.snd)
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  rw [order, List.map_append, List.map_cons] at unique
  have initial : s.validators.data[i]? = some v ∧ refillCandidate config.PQ_FORK_EPOCH s v = true := by
    dsimp only [refillEntries] at member
    split at member
    · cases member
    have h := List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_take member))
    exact ⟨by simpa using List.mk_mem_zipIdx_iff_getElem?.mp h.1, (Bool.and_eq_true_iff.mp h.2).1⟩
  apply foldlM_ok_invariant_of_mem (fun t : BeaconState preset fork =>
    t.validators.data[i]? = some v ∧ refillCandidate config.PQ_FORK_EPOCH t v = true) _ initial folded
  intro a entry b mem held step
  obtain ⟨w, j⟩ := entry
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨idx, converted, ⟨_, e⟩, moved, rfl⟩ := step
  have distinct : i ≠ idx.toNat := by
    rw [(ofNatChecked_ok_iff.mp converted).2]
    rintro rfl
    exact (List.pairwise_append.mp unique).2.2 i (List.mem_map.mpr ⟨_, mem, rfl⟩) i (by simp) rfl
  obtain ⟨read, guard⟩ := moveToActiveValidator_other distinct moved
  exact ⟨read.trans held.1, (guard v).trans held.2⟩

/-- A top-up that changes an assigned activation has an actual booking at the credited index.
It preserves every original exit epoch, including unassigned exits. -/
theorem applyTopUp_frame {churn} (ok : applyTopUp forkEpoch churn s electra index amount = .ok t) :
    t.validators.data.size = s.validators.data.size ∧
      ∀ i old, s.validators.data[i]? = some old → ∃ next, t.validators.data[i]? = some next ∧
        next.exitEpoch = old.exitEpoch ∧ (old.activationEpoch ≠ FAR_FUTURE_EPOCH →
          next.activationEpoch ≠ old.activationEpoch → i = index.toNat ∧ replaced old = true ∧
            ∃ credited rate mid bid, increaseBalance s index amount = .ok credited ∧
              churn credited = .ok rate ∧ refillCandidate forkEpoch credited old = true ∧
              moveToActiveValidator rate credited electra index bid forkEpoch =
                .ok (mid, next.activationEpoch)) := by
  unfold applyTopUp at ok
  obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨entrant, found, rest⟩ := bind_ok_iff.mp rest
  have same : credited.validators = s.validators := by
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit
    rfl
  dsimp only at rest
  split at rest
  · rename_i candidate
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨balance, _, rate, rateOk, ⟨_, won⟩, replacedOk, rfl⟩ := rest
    unfold replaceSmallest at replacedOk
    split at replacedOk
    · cases replacedOk; simp [same]; exact fun _ v h => ⟨v, h, rfl, by simp⟩
    split at replacedOk
    · rename_i target chosen
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replacedOk
      obtain ⟨⟨mid, a⟩, booked, _, write, rfl, _⟩ := replacedOk
      unfold schedule at booked
      obtain ⟨⟨_, _⟩, moved, eq⟩ := bind_ok_iff.mp booked
      cases eq
      obtain ⟨size, entries⟩ := moveToActiveValidator_frame moved
      obtain ⟨targetRead, targetOk, _⟩ := replacementTarget_best chosen
      obtain ⟨_, rfl⟩ := setValidatorAt_ok write
      constructor
      · simpa [BeaconState.putValidator, same] using size
      intro i old read
      rw [← same] at read
      obtain ⟨next, nextRead, exitEq, activation⟩ := entries i old read
      by_cases hit : target = i
      · subst i
        rw [read] at targetRead
        cases targetRead
        simp [BeaconState.putValidator]
      · refine ⟨next, ?_, exitEq, ?_⟩
        · simpa [BeaconState.putValidator, hit] using nextRead
        intro assigned changed
        obtain ⟨rfl, e, returned⟩ := activation changed
        rw [getValidator_eq_ok_iff.mp found] at read
        cases read
        exact ⟨rfl, returned candidate assigned, _, _, _, _, credit, rateOk, candidate, e.symm ▸ moved⟩
    · cases replacedOk; simp [same]; exact fun _ v h => ⟨v, h, rfl, by simp⟩
  · cases rest; simp [same]; exact fun _ v h => ⟨v, h, rfl, by simp⟩

end EthLib.Consensus.PqDeposits
