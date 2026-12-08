module

public import EthLib.Consensus.Transition.PqDeposits
public import EthLib.Consensus.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.Mutators
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the PQ seats of the attesting set

A seat writes the attester records, the consolidation churn and one validator.

It keeps the size of the registry, the PQ registrations and the pending deposits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {state after : BeaconState preset fork}

/-- A step that keeps the size of the registry, the registrations and the pending deposits. -/
def SeatKept (state after : BeaconState preset fork) : Prop :=
  after.validators.data.size = state.validators.data.size ∧
    after.validatorPqRegistrations = state.validatorPqRegistrations ∧
    after.pendingDeposits = state.pendingDeposits

theorem SeatKept.refl (state : BeaconState preset fork) : SeatKept state state :=
  ⟨rfl, rfl, rfl⟩

theorem SeatKept.trans {middle : BeaconState preset fork} (one : SeatKept state middle)
    (two : SeatKept middle after) : SeatKept state after :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

/-- A step that keeps the registry, the registrations and the pending deposits. -/
theorem SeatKept.of_validators (validators : after.validators = state.validators := by rfl)
    (registrations : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl)
    (pending : after.pendingDeposits = state.pendingDeposits := by rfl) : SeatKept state after :=
  ⟨by rw [validators], registrations, pending⟩

theorem seatKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : SeatKept state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  exact ⟨(sameSizes_putValidator _ inside _).1, rfl, rfl⟩

theorem seatKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : SeatKept state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_validators

/-! ## `getSeatEffectiveBalance` -/

/-- The seat balance of a validator is at least its effective balance. -/
theorem effectiveBalance_le_getSeatEffectiveBalance {index : ValidatorIndex} {seat : Gwei}
    (computed : getSeatEffectiveBalance state index = .ok seat) :
    ∃ v, getValidator state index = .ok v ∧ v.effectiveBalance ≤ seat := by
  simp only [getSeatEffectiveBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at computed
  obtain ⟨v, found, _, _, rfl⟩ := computed
  exact ⟨v, found, Std.left_le_max⟩

/-! ## `moveToAttestingSet` -/

/-- A validator that joins the attesting set gets one more record at the end, which holds a seat
from the epoch of the churn.

The step keeps the registry size, the registrations and the pending deposits. -/
theorem moveToAttestingSet_writes {pq : .pq ≤ fork} {index : ValidatorIndex}
    {effectiveBalance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config state pq index effectiveBalance = .ok (after, epoch)) :
    SeatKept state after ∧
      (after.attesterRecords pq).data =
        (state.attesterRecords pq).data.push ⟨index, epoch, FAR_FUTURE_EPOCH⟩ := by
  unfold moveToAttestingSet at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨⟨churned, booked⟩, churnOk, computed⟩ := computed
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnOk
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨v, found, computed⟩ := computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, set, rfl, rfl⟩ := computed
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    exact ⟨⟨(sameSizes_putValidator _ inside _).1, rfl, rfl⟩, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨.of_validators, rfl⟩

/-! ## `replaceAttestingValidator` -/

/-- A replacement moves the entering validator to the attesting set, then ends a record of the
replaced one, so the count of records grows by one. -/
theorem replaceAttestingValidator_writes {pq : .pq ≤ fork} {replaced index : ValidatorIndex}
    {effectiveBalance : Gwei}
    (computed : replaceAttestingValidator config state pq replaced index effectiveBalance =
      .ok after) :
    SeatKept state after ∧
      (after.attesterRecords pq).data.size = (state.attesterRecords pq).data.size + 1 := by
  unfold replaceAttestingValidator at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨⟨moved, _⟩, movedOk, computed⟩ := computed
  obtain ⟨kept, records⟩ := moveToAttestingSet_writes movedOk
  dsimp only at computed
  repeat' split at computed
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at computed; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at computed
       subst computed
       exact ⟨kept.trans .of_validators, by simp [records]⟩)

/-! ## `replaceSmallestAttestingValidator` -/

/-- The smallest replacement keeps the state, or replaces one validator by the entering one. -/
theorem replaceSmallestAttestingValidator_cases {pq : .pq ≤ fork} {index : ValidatorIndex}
    {effectiveBalance : Gwei} {won : Bool}
    (computed : replaceSmallestAttestingValidator config state pq index effectiveBalance =
      .ok (after, won)) :
    (won = false ∧ after = state) ∨
      (won = true ∧ ∃ replaced,
        replaceAttestingValidator config state pq replaced index effectiveBalance = .ok after) := by
  unfold replaceSmallestAttestingValidator at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  -- Every branch but the last keeps the state.
  have kept : ∀ {pair : BeaconState preset fork × Bool},
      (pure (state, false) : Except AccessorError _) = .ok pair → pair = (after, won) →
        won = false ∧ after = state := by
    rintro _ ok rfl
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    exact ⟨ok.2.symm, ok.1.symm⟩
  split at computed
  · exact .inl (kept computed rfl)
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · split at computed
    · exact .inl (kept computed rfl)
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨_, replacedOk, rfl, rfl⟩ := computed
      exact .inr ⟨rfl, _, replacedOk⟩
  · exact .inl (kept computed rfl)

/-- An entry `(index, balance)` comes no later than another in the order of the smallest choice.

That order is by balance, then the highest index first. -/
private def ChosenLe (r e : ValidatorIndex × Gwei) : Prop :=
  r.2.toNat < e.2.toNat ∨ (r.2 = e.2 ∧ e.1.toNat ≤ r.1.toNat)

/-- The fold of the smallest choice keeps an entry that comes no later than each entry it read,
and than its start. -/
private theorem smallest_foldl :
    ∀ (entries : List (ValidatorIndex × Gwei)) (init : Option (ValidatorIndex × Gwei))
      (result : ValidatorIndex × Gwei),
      entries.foldl (fun best entry =>
        match best with
        | none => some entry
        | some old =>
          if entry.2 < old.2 || (entry.2 == old.2 && old.1 < entry.1) then some entry else best)
        init = some result →
      (result ∈ entries ∨ init = some result) ∧ (∀ e ∈ entries, ChosenLe result e) ∧
        ∀ x, init = some x → ChosenLe result x
  | [], init, result, done => by
    simp only [List.foldl_nil] at done
    subst done
    refine ⟨.inr rfl, by simp, fun x same => ?_⟩
    cases same
    exact .inr ⟨rfl, Nat.le_refl _⟩
  | e :: rest, init, result, done => by
    simp only [List.foldl_cons] at done
    -- The accumulator after the head comes no later than the head and than the start.
    have step : ∀ y, (match init with
        | none => some e
        | some old =>
          if e.2 < old.2 || (e.2 == old.2 && old.1 < e.1) then some e else init) = some y →
        (y = e ∨ init = some y) ∧ ChosenLe y e ∧ ∀ x, init = some x → ChosenLe y x := by
      intro y hy
      cases init with
      | none =>
        cases hy
        exact ⟨.inl rfl, .inr ⟨rfl, Nat.le_refl _⟩, fun _ h => by cases h⟩
      | some old =>
        simp only at hy
        split at hy
        · rename_i better
          cases hy
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at better
          refine ⟨.inl rfl, .inr ⟨rfl, Nat.le_refl _⟩, fun x h => ?_⟩
          cases h
          rcases better with lt | ⟨same, lt⟩
          · exact .inl (UInt64.lt_iff_toNat_lt.mp lt)
          · exact .inr ⟨same, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt)⟩
        · rename_i worse
          cases hy
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
            not_or, not_and] at worse
          refine ⟨.inr rfl, ?_, fun x h => ?_⟩
          · have notLt : ¬ e.2.toNat < y.2.toNat := fun h =>
              worse.1 (UInt64.lt_iff_toNat_lt.mpr h)
            by_cases same : e.2 = y.2
            · have : ¬ y.1.toNat < e.1.toNat := fun h =>
                worse.2 same (UInt64.lt_iff_toNat_lt.mpr h)
              exact .inr ⟨same.symm, by omega⟩
            · have ne : e.2.toNat ≠ y.2.toNat := fun h => same (UInt64.toNat_inj.mp h)
              exact .inl (by omega)
          · cases h
            exact .inr ⟨rfl, Nat.le_refl _⟩
    obtain ⟨member, all, start⟩ := smallest_foldl rest _ result done
    -- Order facts on numbers.
    have trans : ∀ {a b c : ValidatorIndex × Gwei}, ChosenLe a b → ChosenLe b c →
        ChosenLe a c := by
      intro a b c ab bc
      rcases ab with ab | ⟨ab, ab'⟩ <;> rcases bc with bc | ⟨bc, bc'⟩
      · exact .inl (by omega)
      · exact .inl (by rw [← bc]; exact ab)
      · exact .inl (by rw [ab]; exact bc)
      · exact .inr ⟨ab.trans bc, by omega⟩
    cases acc : (match init with
        | none => some e
        | some old =>
          if e.2 < old.2 || (e.2 == old.2 && old.1 < e.1) then some e else init) with
    | none =>
      exfalso
      cases init with
      | none => simp at acc
      | some old =>
        simp only at acc
        split at acc <;> simp at acc
    | some y =>
      rw [acc] at member start
      obtain ⟨from_, ye, yinit⟩ := step y acc
      have ry := start y rfl
      refine ⟨?_, fun x xm => ?_, fun x xi => trans ry (yinit x xi)⟩
      · rcases member with m | m
        · exact .inl (List.mem_cons_of_mem _ m)
        · cases m
          rcases from_ with rfl | h
          · exact .inl List.mem_cons_self
          · exact .inr h
      · rcases List.mem_cons.mp xm with rfl | m
        · exact trans ry ye
        · exact all x m

/-- A replaceable validator is active at the current epoch, holds a seat and has no exit. -/
theorem mem_getReplaceableValidatorIndices {pq : .pq ≤ fork} {holder : ValidatorIndex}
    (member : holder ∈ getReplaceableValidatorIndices state pq) :
    holder ∈ getActiveValidatorIndices state (getCurrentEpoch state) ∧
      hasSeat state pq holder = true ∧
      ∃ v, state.validators.data[holder.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH := by
  unfold getReplaceableValidatorIndices at member
  obtain ⟨active, kept⟩ := List.mem_filter.mp member
  simp only [Bool.and_eq_true] at kept
  refine ⟨active, kept.1, ?_⟩
  cases read : state.validators.data[holder.toNat]? with
  | none => simp [read] at kept
  | some v =>
    simp only [read, Option.map_some, Option.getD_some, beq_iff_eq] at kept
    exact ⟨v, rfl, kept.2⟩

/-- A won replacement takes the smallest replaceable validator: the one with the smallest
effective balance, and of those the highest index.

The churn of consolidations passes the activation balance, and the entering balance is larger. -/
theorem replaceSmallestAttestingValidator_best {pq : .pq ≤ fork} {index : ValidatorIndex}
    {effectiveBalance : Gwei}
    (computed : replaceSmallestAttestingValidator config state pq index effectiveBalance =
      .ok (after, true)) :
    ∃ churn replaced v,
      getConsolidationChurnLimit config state = .ok churn ∧
      preset.MIN_ACTIVATION_BALANCE < churn ∧
      replaced ∈ getReplaceableValidatorIndices state pq ∧
      getValidator state replaced = .ok v ∧ v.effectiveBalance < effectiveBalance ∧
      (∀ holder ∈ getReplaceableValidatorIndices state pq, ∀ w,
        getValidator state holder = .ok w →
          v.effectiveBalance < w.effectiveBalance ∨
            v.effectiveBalance = w.effectiveBalance ∧ holder ≤ replaced) ∧
      replaceAttestingValidator config state pq replaced index effectiveBalance = .ok after := by
  unfold replaceSmallestAttestingValidator at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨churn, churnOk, computed⟩ := computed
  split at computed
  · simp [pure, Except.pure] at computed
  rename_i open_
  obtain ⟨replaceable, mapped, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · rename_i smallest smallestBalance chosen
    split at computed
    · simp [pure, Except.pure] at computed
    rename_i larger
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, replacedOk, rfl, -⟩ := computed
    obtain ⟨member, all, -⟩ := smallest_foldl replaceable none _ chosen
    have chosenIn : (smallest, smallestBalance) ∈ replaceable := member.resolve_right (by simp)
    -- The chosen entry is the effective balance of a replaceable validator.
    obtain ⟨x, xIn, xOk⟩ := mapM_ok_mem mapped _ chosenIn
    obtain ⟨v, found, done⟩ := bind_ok_iff.mp xOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    refine ⟨churn, x, v, churnOk, UInt64.not_le.mp open_, xIn, found,
      UInt64.not_le.mp larger, fun holder held w read => ?_, replacedOk⟩
    obtain ⟨y, yIn, yOk⟩ := exists_mem_of_mapM_ok mapped held
    obtain ⟨w', read', done⟩ := bind_ok_iff.mp yOk
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    rw [read, Except.ok.injEq] at read'
    subst read'
    rcases all _ yIn with lt | ⟨same, le⟩
    · exact .inl (UInt64.lt_iff_toNat_lt.mpr lt)
    · exact .inr ⟨same, UInt64.le_iff_toNat_le.mpr le⟩
  · simp [pure, Except.pure] at computed

/-- The smallest replacement keeps the registry size, the registrations and the deposits. -/
theorem seatKept_replaceSmallestAttestingValidator {pq : .pq ≤ fork} {index : ValidatorIndex}
    {effectiveBalance : Gwei} {won : Bool}
    (computed : replaceSmallestAttestingValidator config state pq index effectiveBalance =
      .ok (after, won)) : SeatKept state after := by
  rcases replaceSmallestAttestingValidator_cases computed with ⟨-, rfl⟩ | ⟨-, _, replaced⟩
  · exact .refl _
  · exact (replaceAttestingValidator_writes replaced).1

/-! ## `applyTopUp` and `increaseFrozenEffectiveBalance` -/

/-- A top-up credits the balance, then may give the validator a seat in place of another. -/
theorem seatKept_applyTopUp {pq : .pq ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    (computed : applyTopUp config state pq index amount = .ok after) : SeatKept state after := by
  unfold applyTopUp at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨credited, creditOk, computed⟩ := computed
  have first := seatKept_increaseBalance creditOk
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, ⟨_, _⟩, replaceOk, rfl⟩ := computed
    exact first.trans (seatKept_replaceSmallestAttestingValidator replaceOk)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ first

/-- The frozen effective balance rises at one validator, and nothing else changes. -/
theorem increaseFrozenEffectiveBalance_writes {pq : .pq ≤ fork} {index : ValidatorIndex}
    {amount : Gwei}
    (computed : increaseFrozenEffectiveBalance state pq index amount = .ok after) :
    SeatKept state after ∧ after.attesterRecords = state.attesterRecords := by
  unfold increaseFrozenEffectiveBalance at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ ⟨.refl _, rfl⟩
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ ⟨.refl _, rfl⟩
  obtain ⟨_, _, set⟩ := bind_ok_iff.mp computed
  refine ⟨seatKept_setValidator set, ?_⟩
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-! ## The PQ registry updates -/

/-- The pruning of the attester records writes only the records. -/
theorem pruneAttesterRecords_eq {pq : .pq ≤ fork}
    (computed : pruneAttesterRecords state pq = .ok after) :
    ∃ records, after = { state with attesterRecords := records } := by
  unfold pruneAttesterRecords at computed
  obtain ⟨_, _, done⟩ := bind_ok_iff.mp computed
  cases done
  exact ⟨_, rfl⟩

/-- A relation holds across the seat updates when it holds across each move to the attesting
set and each replacement. -/
theorem processSeatUpdates_of (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s) (trans : ∀ {s m t}, R s m → R m t → R s t)
    (move : ∀ {s t : BeaconState preset fork} {pq : .pq ≤ fork} {index : ValidatorIndex}
      {effectiveBalance : Gwei} {epoch : Epoch},
      moveToAttestingSet config s pq index effectiveBalance = .ok (t, epoch) → R s t)
    (replace : ∀ {s t : BeaconState preset fork} {pq : .pq ≤ fork}
      {replaced index : ValidatorIndex} {effectiveBalance : Gwei},
      replaceAttestingValidator config s pq replaced index effectiveBalance = .ok t → R s t)
    {pq : .pq ≤ fork} (computed : processSeatUpdates config state pq = .ok after) :
    R state after := by
  unfold processSeatUpdates at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact refl _
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seated, seatedOk, replacedOk⟩ := bind_ok_iff.mp computed
  refine trans (foldlM_ok_rel R refl trans (fun s _ t step => ?_) seatedOk)
    (foldlM_ok_rel R refl trans (fun s _ t step => ?_) replacedOk)
  · obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    obtain ⟨⟨moved, _⟩, movedOk, done⟩ := bind_ok_iff.mp step
    cases done
    exact move movedOk
  · obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    exact replace step

/-- A relation holds across the exits of the unseated entrants when it holds across each.

Each sets the exit and withdrawable epochs of an eligible validator with no exit.

The exit epoch is the current epoch of the state before the step. -/
theorem exitUnseatedEntrants_of (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s) (trans : ∀ {s m t}, R s m → R m t → R s t)
    (exit : ∀ {s t : BeaconState preset fork} {position : Nat} {v : Validator}
      {withdrawable : Epoch},
      getValidatorAt s position = .ok v → v.exitEpoch = FAR_FUTURE_EPOCH →
      isEligibleForActivation s v = true →
      addChecked (getCurrentEpoch state) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
        .ok withdrawable →
      s.setValidatorAt position
          { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := withdrawable } =
        .ok t → R s t)
    (computed : exitUnseatedEntrants config state = .ok after) : R state after := by
  unfold exitUnseatedEntrants at computed
  refine foldlM_ok_rel R refl trans (fun s _ t step => ?_) computed
  obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
  split at step
  · rename_i chosen
    simp only [Bool.and_eq_true, beq_iff_eq] at chosen
    obtain ⟨withdrawable, sum, set⟩ := bind_ok_iff.mp step
    exact exit found chosen.1 chosen.2 (by simpa [liftArith, mapError_ok_iff] using sum) set
  · cases step
    exact refl _

end EthLib.Consensus
