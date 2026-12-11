module

public import EthLib.Consensus.Proofs.Transition.AttesterRecordsRun
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.ConsolidationMono

/-!
# Proofs: well-formed attester records over a slot

From PQ a slot keeps the attester records well formed once the end of the consolidation queue
after it is below `FAR_FUTURE_EPOCH`. Each booking of a seat lands no later
than that end, so it is below `FAR_FUTURE_EPOCH` too.

At an epoch boundary the prune moves the counting invariant to the current epoch, and the rest of
the epoch keeps it there: an exit of a validator with a record is set after the current epoch, a
seat goes to a validator in place after it, and a seat is handed over only by an attesting holder.
-/

@[expose] public section

namespace EthLib.Consensus

open Base AttesterRecords

variable {preset : Preset} {fork : Base.Fork}

/-! ## The counting invariant at an epoch -/

/-- Well-formed records, with the counting invariant after the epoch processing at `c`. -/
structure RecordsCountedAt (config : Config) (c : Nat) (s : BeaconState preset fork)
    (pq : .pq ≤ fork) : Prop where
  unique : s.AttesterRecordsUnique
  inRegistry : ∀ r ∈ records s pq, r.validatorIndex.toNat < s.validators.data.size
  activated : ∀ r ∈ records s pq, ∃ v, s.validators.data[r.validatorIndex.toNat]? = some v ∧
    v.activationEpoch ≠ FAR_FUTURE_EPOCH
  counted : Bound3 config.MAX_ACTIVE_VALIDATORS.toNat c
    (s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) (exitOf s) (records s pq)

theorem RecordsWellFormed.countedAt {config : Config} {s : BeaconState preset fork}
    {pq : .pq ≤ fork} (wf : RecordsWellFormed config s pq) :
    RecordsCountedAt config ((getCurrentEpoch s).toNat - 1) s pq :=
  ⟨wf.unique, wf.inRegistry, wf.activated, wf.counted⟩

theorem RecordsCountedAt.wellFormed {config : Config} {s : BeaconState preset fork}
    {pq : .pq ≤ fork} (holds : RecordsCountedAt config ((getCurrentEpoch s).toNat - 1) s pq) :
    RecordsWellFormed config s pq :=
  ⟨holds.unique, holds.inRegistry, holds.activated, holds.counted⟩

/-- The exit epoch of a validator of the registry, as a number. -/
theorem exitOf_of_getElem? {s : BeaconState preset fork} {i : ValidatorIndex} {v : Validator}
    (read : s.validators.data[i.toNat]? = some v) : exitOf s i = v.exitEpoch.toNat := by
  simp [exitOf, read]

/-- A step that keeps the records, never lowers the end of the consolidation queue, and grows the
registry. An activated validator stays activated, and its exit stays, or goes from
`FAR_FUTURE_EPOCH` to an epoch after `c`. -/
structure CalmStep (c : Nat) (pq : .pq ≤ fork) (s t : BeaconState preset fork) : Prop where
  records : t.attesterRecords = s.attesterRecords
  earliest : s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤
    t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)
  grows : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.activationEpoch ≠ FAR_FUTURE_EPOCH → ∃ w, t.validators.data[i]? = some w ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
      (w.exitEpoch = v.exitEpoch ∨ v.exitEpoch = FAR_FUTURE_EPOCH ∧ c < w.exitEpoch.toNat)

namespace CalmStep

variable {c : Nat} {pq : .pq ≤ fork}

theorem refl (s : BeaconState preset fork) : CalmStep c pq s s :=
  ⟨rfl, UInt64.le_refl _, Nat.le_refl _, fun _ v found act => ⟨v, found, act, .inl rfl⟩⟩

theorem trans {s m t : BeaconState preset fork} (one : CalmStep c pq s m)
    (two : CalmStep c pq m t) : CalmStep c pq s t := by
  refine ⟨two.records.trans one.records, UInt64.le_trans one.earliest two.earliest,
    Nat.le_trans one.grows two.grows, fun i v found act => ?_⟩
  obtain ⟨u, mid, uAct, first⟩ := one.validators i v found act
  obtain ⟨w, last, wAct, second⟩ := two.validators i u mid uAct
  refine ⟨w, last, wAct, ?_⟩
  rcases first with same | ⟨far, late⟩ <;> rcases second with same' | ⟨far', late'⟩
  · exact .inl (same'.trans same)
  · exact .inr ⟨same ▸ far', late'⟩
  · exact .inr ⟨far, same' ▸ late⟩
  · exact .inr ⟨far, late'⟩

/-- A step calm at an epoch is calm at every earlier one. -/
theorem mono {c' : Nat} {s t : BeaconState preset fork} (step : CalmStep c pq s t)
    (le : c' ≤ c) : CalmStep c' pq s t := by
  refine ⟨step.records, step.earliest, step.grows, fun i v found act => ?_⟩
  obtain ⟨w, read, wAct, change⟩ := step.validators i v found act
  refine ⟨w, read, wAct, ?_⟩
  rcases change with same | ⟨far, late⟩
  · exact .inl same
  · exact .inr ⟨far, by omega⟩

end CalmStep

/-- A calm step keeps the records counted at `c`. -/
theorem RecordsCountedAt.calm {config : Config} {c : Nat} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} (holds : RecordsCountedAt config c s pq)
    (step : CalmStep c pq s t) (below : c < FAR_FUTURE_EPOCH.toNat) :
    RecordsCountedAt config c t pq := by
  have same : records t pq = records s pq := by simp [records, step.records]
  refine ⟨fun pq' => ?_, fun r member => ?_, fun r member => ?_, ?_⟩
  · unfold getAttesterIndices; rw [step.records]; exact holds.unique pq'
  · exact Nat.lt_of_lt_of_le (holds.inRegistry r (same ▸ member)) step.grows
  · obtain ⟨v, read, act⟩ := holds.activated r (same ▸ member)
    obtain ⟨w, read', act', -⟩ := step.validators _ v read act
    exact ⟨w, read', act'⟩
  · rw [same]
    refine (holds.counted.raise step.earliest).exits (fun r member => ?_) below
    obtain ⟨v, read, act⟩ := holds.activated r member
    obtain ⟨w, read', -, change⟩ := step.validators _ v read act
    rw [exitOf_of_getElem? read, exitOf_of_getElem? read']
    rcases change with keep | ⟨far, late⟩
    · exact .inl (by rw [keep])
    · refine .inr ⟨by rw [far], late, ?_⟩
      rw [far]
      have := w.exitEpoch.toNat_lt
      change _ ≤ 2 ^ 64 - 1
      omega

/-- A step that keeps the records, the slot, the end of the consolidation queue, and the
activation and exit epochs of each validator, and grows the registry. -/
structure RecordsQuietStep (s t : BeaconState preset fork) : Prop where
  records : t.attesterRecords = s.attesterRecords
  slot : t.slot = s.slot
  earliest : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch
  grows : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → ∃ w,
    t.validators.data[i]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
      w.exitEpoch = v.exitEpoch

namespace RecordsQuietStep

theorem refl (s : BeaconState preset fork) : RecordsQuietStep s s :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ v found => ⟨v, found, rfl, rfl⟩⟩

theorem trans {s m t : BeaconState preset fork} (one : RecordsQuietStep s m)
    (two : RecordsQuietStep m t) :
    RecordsQuietStep s t := by
  refine ⟨two.records.trans one.records, two.slot.trans one.slot,
    two.earliest.trans one.earliest, Nat.le_trans one.grows two.grows, fun i v found => ?_⟩
  obtain ⟨u, mid, a, e⟩ := one.validators i v found
  obtain ⟨w, last, a', e'⟩ := two.validators i u mid
  exact ⟨w, last, a'.trans a, e'.trans e⟩

theorem of_data {s t : BeaconState preset fork} (records : t.attesterRecords = s.attesterRecords)
    (slot : t.slot = s.slot)
    (earliest : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch)
    (same : t.validators.data = s.validators.data) : RecordsQuietStep s t :=
  ⟨records, slot, earliest, Nat.le_of_eq (by rw [same]),
    fun _ v found => ⟨v, by rw [same]; exact found, rfl, rfl⟩⟩

/-- A write of a validator that keeps its activation and exit epochs is quiet. -/
theorem of_setValidatorAt {s t : BeaconState preset fork} {position : Nat}
    {old new : Validator} (read : s.validators.data[position]? = some old)
    (activation : new.activationEpoch = old.activationEpoch)
    (exit : new.exitEpoch = old.exitEpoch)
    (set : s.setValidatorAt position new = .ok t) : RecordsQuietStep s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, rfl, rfl, by simp [BeaconState.putValidator], fun i v found => ?_⟩
  by_cases at_ : i = position
  · subst at_
    obtain rfl := Option.some.inj (read.symm.trans found)
    exact ⟨new, by simp [BeaconState.putValidator, inside], activation, exit⟩
  · exact ⟨v, by simpa [BeaconState.putValidator, Ne.symm at_] using found, rfl, rfl⟩

theorem of_setValidator {s t : BeaconState preset fork} {index : ValidatorIndex}
    {old new : Validator} (read : s.validators.data[index.toNat]? = some old)
    (activation : new.activationEpoch = old.activationEpoch)
    (exit : new.exitEpoch = old.exitEpoch)
    (set : s.setValidator index new = .ok t) : RecordsQuietStep s t :=
  .of_setValidatorAt read activation exit (by rwa [← setValidator_eq_setValidatorAt])

/-- A quiet step is calm at every epoch. -/
theorem calm {s t : BeaconState preset fork} {c : Nat} {pq : .pq ≤ fork}
    (step : RecordsQuietStep s t) :
    CalmStep c pq s t :=
  ⟨step.records, by rw [step.earliest]; exact UInt64.le_refl _, step.grows,
    fun i v found act => by
      obtain ⟨w, read, a, e⟩ := step.validators i v found
      exact ⟨w, read, a ▸ act, .inl e⟩⟩

end RecordsQuietStep

/-- A quiet step keeps the records counted at any `c`. -/
theorem RecordsCountedAt.quiet {config : Config} {c : Nat} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} (holds : RecordsCountedAt config c s pq)
    (step : RecordsQuietStep s t) (below : c < FAR_FUTURE_EPOCH.toNat) :
    RecordsCountedAt config c t pq := by
  have same : records t pq = records s pq := by simp [records, step.records]
  refine ⟨fun pq' => ?_, fun r member => ?_, fun r member => ?_, ?_⟩
  · unfold getAttesterIndices; rw [step.records]; exact holds.unique pq'
  · exact Nat.lt_of_lt_of_le (holds.inRegistry r (same ▸ member)) step.grows
  · obtain ⟨v, read, act⟩ := holds.activated r (same ▸ member)
    obtain ⟨w, read', a, -⟩ := step.validators _ v read
    exact ⟨w, read', a ▸ act⟩
  · rw [same, step.earliest]
    refine holds.counted.exits (fun r member => .inl ?_) below
    obtain ⟨v, read, -⟩ := holds.activated r member
    obtain ⟨w, read', -, e⟩ := step.validators _ v read
    rw [exitOf_of_getElem? read, exitOf_of_getElem? read', e]

/-! ## The quiet stages of an epoch -/

theorem RecordsQuietStep.of_increaseBalance {s t : BeaconState preset fork} {index : ValidatorIndex}
    {delta : Gwei} (computed : increaseBalance s index delta = .ok t) : RecordsQuietStep s t := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  exact .of_data rfl rfl rfl rfl

theorem RecordsQuietStep.of_decreaseBalance {s t : BeaconState preset fork} {index : ValidatorIndex}
    {delta : Gwei} (computed : decreaseBalance s index delta = .ok t) : RecordsQuietStep s t := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_data rfl rfl rfl rfl

theorem RecordsQuietStep.of_increaseFrozenEffectiveBalance {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    (computed : increaseFrozenEffectiveBalance s pq index amount = .ok t) :
    RecordsQuietStep s t := by
  unfold increaseFrozenEffectiveBalance at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed; exact .refl _
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed; exact .refl _
  obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
  exact .of_setValidator (getValidator_eq_ok_iff.mp found) (by rfl) (by rfl) set

theorem RecordsQuietStep.of_passPendingConsolidations {nextEpoch : Epoch} :
    ∀ (consolidations : List PendingConsolidation) (s : BeaconState preset fork) result,
      passPendingConsolidations nextEpoch s consolidations = .ok result →
      RecordsQuietStep s result.1
  | [], s, result, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed; exact .refl _
  | c :: rest, s, result, computed => by
    simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨source, -, computed⟩ := computed
    split at computed
    · obtain ⟨⟨u, read⟩, passed, last⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact RecordsQuietStep.of_passPendingConsolidations rest s (u, read) passed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed; exact .refl _
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨lowered, loweredOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨raised, raisedOk, computed⟩ := bind_ok_iff.mp computed
    have head := (RecordsQuietStep.of_decreaseBalance (liftAccessor_ok.mp loweredOk)).trans
      (RecordsQuietStep.of_increaseBalance (liftAccessor_ok.mp raisedOk))
    split at computed
    · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨⟨u, read⟩, passed, last⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact head.trans ((RecordsQuietStep.of_increaseFrozenEffectiveBalance
        (liftAccessor_ok.mp frozenOk)).trans
        (RecordsQuietStep.of_passPendingConsolidations rest frozen (u, read) passed))
    · obtain ⟨m, mOk, computed⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at mOk
      subst mOk
      obtain ⟨⟨u, read⟩, passed, last⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact head.trans (RecordsQuietStep.of_passPendingConsolidations rest raised (u, read) passed)

/-- Every epoch stage but the registry updates, the pending deposits and the seat pass is quiet. -/
theorem EpochStage.Edge.quietStep {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits) (seats : stage ≠ .seats := by decide) :
    RecordsQuietStep s t := by
  by_cases balances : stage = .effectiveBalances
  · subst balances
    simp only [EpochStage.Edge] at edge
    exact processEffectiveBalanceUpdates_induction (RecordsQuietStep s)
      (fun current index next held step => by
        unfold updateEffectiveBalance at step
        obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
        obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
        obtain ⟨_, -, set⟩ := bind_ok_iff.mp step
        exact held.trans (RecordsQuietStep.of_setValidatorAt
          (getValidatorAt_eq_ok_iff.mp (liftAccessor_ok.mp found)) (by rfl) (by rfl)
          (liftAccessor_ok.mp set)))
      (.refl s) edge
  by_cases consolidations : stage = .pendingConsolidations
  · subst consolidations
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processPendingConsolidations, bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, -, ⟨u, read⟩, passed, last⟩ := edge
      simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      have step := RecordsQuietStep.of_passPendingConsolidations _ s _ passed
      exact step.trans (.of_data rfl rfl rfl rfl)
    · exact edge ▸ .refl _
  obtain ⟨records, validators, slot, earliest⟩ :=
    edge.attesterRecords ⟨other.1, other.2, consolidations, balances⟩ seats
  exact .of_data records slot earliest (congrArg (·.data) validators)

/-! ## Steps of an epoch processing -/

/-- An epoch below `FAR_FUTURE_EPOCH` stays below it under any lower one. -/
theorem ne_far_of_le {a b : Epoch} (le : a ≤ b) (far : b ≠ FAR_FUTURE_EPOCH) :
    a ≠ FAR_FUTURE_EPOCH := by
  rintro rfl
  apply far
  apply UInt64.toNat_inj.mp
  have le' := UInt64.le_iff_toNat_le.mp le
  have := b.toNat_lt
  change _ = 2 ^ 64 - 1
  change 2 ^ 64 - 1 ≤ _ at le'
  omega

/-- A step of the epoch processing at `c`: it keeps the slot, never lowers the end of the
consolidation queue, and keeps the records counted at `c` when that end stays below
`FAR_FUTURE_EPOCH`. -/
def CountStep (config : Config) (c : Nat) (pq : .pq ≤ fork) (s t : BeaconState preset fork) :
    Prop :=
  t.slot = s.slot ∧ s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤
    t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ∧
  ((getCurrentEpoch s).toNat = c → RecordsCountedAt config c s pq →
    t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH →
    RecordsCountedAt config c t pq)

namespace CountStep

variable {config : Config} {c : Nat} {pq : .pq ≤ fork}

theorem refl (s : BeaconState preset fork) : CountStep config c pq s s :=
  ⟨rfl, UInt64.le_refl _, fun _ holds _ => holds⟩

theorem trans {s m t : BeaconState preset fork} (one : CountStep config c pq s m)
    (two : CountStep config c pq m t) : CountStep config c pq s t := by
  refine ⟨two.1.trans one.1, UInt64.le_trans one.2.1 two.2.1, fun epoch holds far => ?_⟩
  have same : getCurrentEpoch m = getCurrentEpoch s := by simp only [getCurrentEpoch, one.1]
  exact two.2.2 (same ▸ epoch) (one.2.2 epoch holds (ne_far_of_le two.2.1 far)) far

theorem of_quiet {s t : BeaconState preset fork} (step : RecordsQuietStep s t)
    (below : c < FAR_FUTURE_EPOCH.toNat) : CountStep config c pq s t :=
  ⟨step.slot, by rw [step.earliest]; exact UInt64.le_refl _,
    fun _ holds _ => holds.quiet step below⟩

theorem of_calm {s t : BeaconState preset fork} (step : CalmStep c pq s t) (slot : t.slot = s.slot)
    (below : c < FAR_FUTURE_EPOCH.toNat) : CountStep config c pq s t :=
  ⟨slot, step.earliest, fun _ holds _ => holds.calm step below⟩

end CountStep

/-- Counted records follow activation. -/
theorem RecordsCountedAt.follow {config : Config} {c : Nat} {pq : .pq ≤ fork}
    {s : BeaconState preset fork} (holds : RecordsCountedAt config c s pq) :
    RecordsFollowActivation s pq := fun r member =>
  let ⟨v, read, act⟩ := holds.activated r member
  ⟨v, read, fun far => absurd far act⟩

/-! ## Moves and replacements -/

/-- A move keeps every activated validator, and every exit. -/
theorem moveToAttestingSet_keeps {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {balance : Gwei} {b : Epoch}
    (moved : moveToAttestingSet config s pq index balance = .ok (t, b)) :
    (∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH → t.validators.data[i]? = some v) ∧
    exitOf t = exitOf s ∧ t.validators.data.size = s.validators.data.size ∧
    (∃ w, t.validators.data[index.toNat]? = some w ∧
      (b ≠ FAR_FUTURE_EPOCH → w.activationEpoch ≠ FAR_FUTURE_EPOCH)) := by
  obtain ⟨v, read, each⟩ := moveToAttestingSet_validators moved
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  have exits : ∀ i : Nat, (t.validators.data[i]?.map (·.exitEpoch)) =
      (s.validators.data[i]?.map (·.exitEpoch)) := fun i => by
    rw [each i]
    split
    · rename_i at_; subst at_; rw [read]; split <;> rfl
    · rfl
  refine ⟨fun i u found act => ?_, funext fun i => by simp only [exitOf, exits], ?_,
    ⟨if v.activationEpoch = FAR_FUTURE_EPOCH then { v with activationEpoch := b } else v,
      (each index.toNat).trans (by simp), fun notFar => ?_⟩⟩
  · rw [each i]
    split
    · rename_i at_; subst at_
      obtain rfl := Option.some.inj (read.symm.trans found)
      simp [act]
    · exact found
  · apply Nat.le_antisymm
    · refine Nat.le_of_not_lt fun more => ?_
      have := each s.validators.data.size
      split at this
      · omega
      · simp [Array.getElem?_eq_getElem more] at this
    · refine Nat.le_of_not_lt fun less => ?_
      have := each t.validators.data.size
      split at this <;> simp [Array.getElem?_eq_getElem less] at this
  · split <;> assumption

/-- A move to a free seat at the current epoch, of a validator with no record that stays after
it, keeps the records counted, once its booking is below `FAR_FUTURE_EPOCH`. -/
theorem RecordsCountedAt.move {config : Config} {c : Nat} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei} {b : Epoch}
    (holds : RecordsCountedAt config c s pq) (epoch : (getCurrentEpoch s).toNat = c)
    (fresh : index ∉ (records s pq).map (·.validatorIndex))
    (free : count (holder (exitOf s) c) (records s pq) < config.MAX_ACTIVE_VALIDATORS.toNat)
    (stays : c < exitOf s index) (notFar : b ≠ FAR_FUTURE_EPOCH)
    (moved : moveToAttestingSet config s pq index balance = .ok (t, b)) :
    RecordsCountedAt config c t pq := by
  obtain ⟨appended, earliest, booked, first, -⟩ := moveToAttestingSet_records moved
  obtain ⟨keeps, exits, size, w, readNew, actNew⟩ := moveToAttestingSet_keeps moved
  obtain ⟨tUnique, -⟩ := moveToAttestingSet_follow (holds.unique pq) holds.follow fresh moved
  refine ⟨fun _ => tUnique, fun r member => ?_, fun r member => ?_, ?_⟩
  · rw [appended, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact size ▸ holds.inRegistry r old
    · exact (Array.getElem?_eq_some_iff.mp readNew).1
  · rw [appended, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · obtain ⟨v, read, act⟩ := holds.activated r old
      exact ⟨v, keeps _ v read act, act⟩
    · exact ⟨w, readNew, actNew notFar⟩
  · rw [appended, earliest, exits]
    exact holds.counted.move free booked (by omega) stays

/-- A replacement writes the validators of a move. -/
theorem replaceAttestingValidator_move {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {replaced index : ValidatorIndex} {balance : Gwei}
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    ∃ m b recs, moveToAttestingSet config s pq index balance = .ok (m, b) ∧
      t = { m with attesterRecords := recs } := by
  rw [replaceAttestingValidator_eq] at replace
  obtain ⟨⟨m, b⟩, moved, rest⟩ := bind_ok_iff.mp replace
  simp only at rest
  split at rest
  · split at rest
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      exact ⟨m, b, _, moved, rest.symm⟩
    · cases rest
  · cases rest

/-- A replacement keeps every activated validator, every exit, and the size of the registry. -/
theorem replaceAttestingValidator_keeps {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {replaced index : ValidatorIndex} {balance : Gwei}
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    (∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH → t.validators.data[i]? = some v) ∧
    exitOf t = exitOf s ∧ t.validators.data.size = s.validators.data.size := by
  obtain ⟨m, b, recs, moved, rfl⟩ := replaceAttestingValidator_move replace
  exact (moveToAttestingSet_keeps moved).imp_right (·.imp_right (·.1))

/-- A replacement at the current epoch of an attesting seat record, whose validator is not
exiting, by a validator with no record that stays after it, keeps the records counted, once the
booking is below `FAR_FUTURE_EPOCH`. -/
theorem RecordsCountedAt.replace {config : Config} {c : Nat} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {replaced index : ValidatorIndex} {balance : Gwei}
    {r : AttesterRecord} (holds : RecordsCountedAt config c s pq)
    (epoch : (getCurrentEpoch s).toNat = c)
    (fresh : index ∉ (records s pq).map (·.validatorIndex))
    (stays : c < exitOf s index) (member : r ∈ records s pq) (named : r.validatorIndex = replaced)
    (seated : seat r) (attesting : r.attesterActivationEpoch.toNat ≤ c)
    (notExiting : exitOf s replaced = FAR_FUTURE_EPOCH.toNat)
    (below : c < FAR_FUTURE_EPOCH.toNat)
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t)
    (notFar : t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    RecordsCountedAt config c t pq := by
  have held : replaced ∈ (records s pq).map (·.validatorIndex) :=
    List.mem_map.mpr ⟨r, member, named⟩
  obtain ⟨b, k, hk, found, written, earliest, booked, first, -⟩ :=
    replaceAttestingValidator_records fresh held replace
  obtain ⟨keeps, exits, size⟩ := replaceAttestingValidator_keeps replace
  obtain ⟨v, read, act⟩ := holds.activated r member
  obtain ⟨tUnique, -⟩ := replaceAttestingValidator_follow (holds.unique pq) holds.follow fresh
    held ⟨v, named ▸ read, act⟩ replace
  obtain ⟨m, b', recs, moved, shape⟩ := replaceAttestingValidator_move replace
  obtain ⟨-, -, -, w, readNew, actNew⟩ := moveToAttestingSet_keeps moved
  have bEq : b' = b := by
    rw [← (moveToAttestingSet_records moved).2.1, ← earliest, shape]
  subst bEq
  have newRead : t.validators.data[index.toNat]? = some w := by rw [shape]; exact readNew
  obtain ⟨_, named', _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have atK : (records s pq)[k] = r :=
    List.inj_on_of_nodup_map (holds.unique pq) (List.getElem_mem hk) member
      (by rw [named]; simpa using named')
  have old : ∀ x ∈ (records s pq).set k { (records s pq)[k] with attesterExitEpoch := b' },
      ∃ y ∈ records s pq, x.validatorIndex = y.validatorIndex := fun x inside => by
    rcases List.mem_or_eq_of_mem_set inside with old | rfl
    · exact ⟨x, old, rfl⟩
    · exact ⟨_, List.getElem_mem hk, rfl⟩
  refine ⟨fun _ => tUnique, fun x member' => ?_, fun x member' => ?_, ?_⟩
  · rw [written, List.mem_append, List.mem_singleton] at member'
    rcases member' with inside | rfl
    · obtain ⟨y, inS, same⟩ := old x inside
      exact size ▸ same ▸ holds.inRegistry y inS
    · exact (Array.getElem?_eq_some_iff.mp newRead).1
  · rw [written, List.mem_append, List.mem_singleton] at member'
    rcases member' with inside | rfl
    · obtain ⟨y, inS, same⟩ := old x inside
      obtain ⟨u, read', act'⟩ := holds.activated y inS
      exact ⟨u, same ▸ keeps _ u read' act', act'⟩
    · exact ⟨w, newRead, actNew (earliest ▸ notFar)⟩
  · rw [written, earliest, exits]
    exact holds.counted.displace hk (atK ▸ seated) (atK ▸ attesting)
      (by rw [atK, named]; exact notExiting) below (by omega) booked (earliest ▸ notFar) stays

/-- An attesting validator with a seat has a seat record that attests at the epoch. -/
theorem displaceable_facts {s : BeaconState preset fork} {pq : .pq ≤ fork} {d : ValidatorIndex}
    {e : Epoch} (attesting : isAttestingValidator s pq d e = true)
    (seated : hasSeat s pq d = true) :
    ∃ r ∈ records s pq, r.validatorIndex = d ∧ seat r ∧ r.attesterActivationEpoch ≤ e := by
  unfold isAttestingValidator at attesting
  unfold hasSeat at seated
  rcases found : getAttesterRecord? s pq d with _ | r
  · simp [found] at attesting
  rcases read : s.validators.data[d.toNat]? with _ | v
  · simp [found, read] at attesting
  simp only [found, read, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at attesting seated
  unfold getAttesterRecord? at found
  rw [← Array.find?_toList] at found
  exact ⟨r, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, seated.1,
    attesting.1.2⟩

/-- A validator read as not exiting has exit `FAR_FUTURE_EPOCH`. -/
theorem exitOf_far {s : BeaconState preset fork} {d : ValidatorIndex}
    (far : (s.validators.data[d.toNat]?.map (·.exitEpoch == FAR_FUTURE_EPOCH)).getD false = true) :
    exitOf s d = FAR_FUTURE_EPOCH.toNat := by
  rcases read : s.validators.data[d.toNat]? with _ | v
  · simp [read] at far
  · simp only [read, Option.map_some, Option.getD_some, beq_iff_eq] at far
    rw [exitOf_of_getElem? read, far]

/-- A new validator keeps the records, the slot, the end of the consolidation queue and every
validator of the registry. -/
theorem RecordsQuietStep.of_addValidatorToRegistry {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount = .ok t) :
    RecordsQuietStep s t := by
  have pushed := addValidatorToRegistry_validators_eq_push computed
  have rest : t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot ∧
      t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
    unfold addValidatorToRegistry at computed
    split at computed
    · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
      exact ⟨rfl, rfl, rfl⟩
    · split at computed
      · cases computed
        exact ⟨rfl, rfl, rfl⟩
      · cases computed
  refine ⟨rest.1, rest.2.1, rest.2.2, by rw [pushed]; simp, fun i v found => ⟨v, ?_, rfl, rfl⟩⟩
  rw [pushed, Array.getElem?_push]
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  simp [Nat.ne_of_lt inside, found]

/-- A pending deposit is quiet.

It writes a balance, appends a validator or appends a registration. -/
theorem RecordsQuietStep.of_applyPendingDeposit {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks s deposit = .ok t) : RecordsQuietStep s t :=
  applyPendingDeposit_of RecordsQuietStep RecordsQuietStep.refl (fun one two => one.trans two)
    (fun raised => .of_increaseBalance raised) (fun added => .of_addValidatorToRegistry added)
    (fun _ _ _ _ => .of_data rfl rfl rfl rfl) computed

/-- From PQ, the pending deposits of an epoch are quiet. -/
theorem EpochStage.Edge.quiet_pendingDeposits {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} (pq : .pq ≤ fork)
    (edge : EpochStage.Edge config checks .pendingDeposits s t) : RecordsQuietStep s t := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  simp only [EpochStage.Edge, electra, processPendingDepositsAtFork, ↓reduceDIte] at edge
  exact processPendingDeposits_of RecordsQuietStep RecordsQuietStep.refl
    (fun one two => one.trans two) (fun applied => .of_applyPendingDeposit applied)
    (fun _ _ _ => .of_data rfl rfl rfl rfl) edge

/-- From PQ, the pending deposits of an epoch are a step of its processing. -/
theorem EpochStage.Edge.countStep_pendingDeposits {config : Config} {checks : SignatureChecks}
    {c : Nat} {s t : BeaconState preset fork} (pq : .pq ≤ fork)
    (edge : EpochStage.Edge config checks .pendingDeposits s t)
    (below : c < FAR_FUTURE_EPOCH.toNat) : CountStep config c pq s t :=
  .of_quiet (edge.quiet_pendingDeposits pq) below

/-! ## The registry updates -/

/-- A sublist of counted records stays counted at the same epoch. -/
theorem AttesterRecords.Bound3.sublist {M c : Nat} {Q : Epoch} {vx : ValidatorIndex → Nat}
    {rs kept : List AttesterRecord} (holds : Bound3 M c Q vx rs) (sub : kept.Sublist rs) :
    Bound3 M c Q vx kept := by
  refine ⟨fun e le => Nat.le_trans (count_sublist sub) (holds.weigh e le),
    Nat.le_trans (count_sublist sub) holds.holders, ?_,
    fun r member s => holds.handover r (sub.subset member) s,
    fun r member => holds.kept r (sub.subset member)⟩
  have := count_sublist (p := lag vx c) sub
  have := count_sublist (p := newHand c) sub
  have := count_sublist (p := early vx c) sub
  have := holds.pair
  omega

/-- The prune moves the counting invariant from the previous epoch to the current one. -/
theorem RecordsCountedAt.prune {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork}
    (holds : RecordsCountedAt config ((getCurrentEpoch s).toNat - 1) s pq)
    (pruned : pruneAttesterRecords s pq = .ok t) :
    RecordsCountedAt config (getCurrentEpoch s).toNat t pq := by
  obtain ⟨sub, kept, earliest, -, validators⟩ := pruneAttesterRecords_records pruned
  have exits : exitOf t = exitOf s := by unfold exitOf; rw [validators]
  have prev := getPreviousEpoch_toNat s
  refine ⟨fun _ => Unique.sublist (holds.unique pq) sub, fun r member => ?_, fun r member => ?_, ?_⟩
  · rw [validators]; exact holds.inRegistry r (sub.subset member)
  · rw [validators]; exact holds.activated r (sub.subset member)
  · rw [earliest, exits]
    rcases Nat.eq_zero_or_pos (getCurrentEpoch s).toNat with zero | pos
    · rw [zero] at holds ⊢
      exact holds.counted.sublist sub
    · have := holds.counted.prune sub
        (fun r member => by
          have := UInt64.lt_iff_toNat_lt.mp (kept r member).1
          omega)
        (fun r member => by
          obtain ⟨v, read, late⟩ := (kept r member).2
          rw [exitOf_of_getElem? read]
          have := UInt64.lt_iff_toNat_lt.mp late
          omega)
      rwa [Nat.sub_add_cancel pos] at this

/-- From Electra, starting an exit keeps the end of the consolidation queue. -/
theorem initiateValidatorExit_earliest {config : Config} {s t : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config s index = .ok t) :
    t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-- From PQ, starting an exit is calm at the current epoch. -/
theorem CalmStep.of_initiateValidatorExit {config : Config} {c : Nat} (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t)
    (epoch : (getCurrentEpoch s).toNat = c) : CalmStep c pq s t := by
  have activity := ActivityStep.of_initiateValidatorExit computed
  have later := exitsLater_initiateValidatorExit (Nat.le_trans (by decide) pq) computed
  refine ⟨activity.records, by rw [initiateValidatorExit_earliest computed]; exact UInt64.le_refl _,
    Nat.le_of_eq (sameSizes_initiateValidatorExit computed).1.symm, fun i v found act => ?_⟩
  obtain ⟨w, read, change⟩ := later.exits i v found
  obtain ⟨w', read', back⟩ := activity.kept i v found
  obtain rfl := Option.some.inj (read.symm.trans read')
  refine ⟨w, read, fun far => act (back far), ?_⟩
  rcases change with same | ⟨far, late⟩
  · exact .inl same
  · exact .inr ⟨far, by omega⟩

/-- From PQ, a registry entry update is calm at the current epoch. -/
theorem CalmStep.of_updateRegistryEntryElectra {config : Config} {c : Nat} (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {epoch : Epoch} {index : Nat}
    (computed : updateRegistryEntryElectra config epoch s index = .ok t)
    (current : (getCurrentEpoch s).toNat = c) : CalmStep c pq s t ∧ t.slot = s.slot := by
  have slot := (ActivityStep.of_updateRegistryEntryElectra pq computed).slot
  refine ⟨?_, slot⟩
  unfold updateRegistryEntryElectra at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨v, found, computed⟩ := computed
  have read := getValidatorAt_eq_ok_iff.mp found
  split at computed
  · obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
    exact (RecordsQuietStep.of_setValidatorAt read (by rfl) (by rfl) (liftAccessor_ok.mp set)).calm
  split at computed
  · obtain ⟨_, -, exited⟩ := bind_ok_iff.mp computed
    exact .of_initiateValidatorExit pq (liftAccessor_ok.mp exited) current
  split at computed
  · rename_i early
    simp only [Bool.and_eq_true, decide_eq_true_eq] at early
    exact absurd early.1 (Nat.not_lt_of_le pq)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact .refl _

/-- The exits of unseated entrants are calm: they touch only validators not activated. -/
theorem CalmStep.of_exitUnseatedEntrants {config : Config} {c : Nat} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} (computed : exitUnseatedEntrants config s pq = .ok t) :
    CalmStep c pq s t ∧ t.slot = s.slot := by
  have unactivated := exitUnseatedEntrants_unactivated computed
  have activity := ActivityStep.of_exitUnseatedEntrants computed
  -- Each position is kept or has its exit written, which leaves the queue end alone.
  have earliest : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
    unfold exitUnseatedEntrants at computed
    refine foldlM_ok_rel
      (fun a b : BeaconState preset fork =>
        b.earliestConsolidationEpoch = a.earliestConsolidationEpoch)
      (fun _ => rfl) (fun one two => two.trans one) (fun w position w' step => ?_) computed
    obtain ⟨v, -, step⟩ := bind_ok_iff.mp step
    simp only [bind, Except.bind, pure, Except.pure] at step
    repeat' split at step
    all_goals first
      | (cases step; rfl)
      | cases step
      | (obtain ⟨_, rfl⟩ := setValidatorAt_ok step; rfl)
  refine ⟨⟨activity.records, by rw [earliest]; exact UInt64.le_refl _,
    Nat.le_of_eq unactivated.1.symm, fun i v found act => ?_⟩, activity.slot⟩
  obtain ⟨w, read, -, change⟩ := unactivated.2 i v found
  rcases change with rfl | ⟨far, -⟩
  · exact ⟨w, read, act, .inl rfl⟩
  · exact absurd far act

/-! ## The seat updates -/

/-- A step of the seat updates: it keeps the slot and every exit, and never lowers the end of the
consolidation queue. -/
def SeatSettled (pq : .pq ≤ fork) (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤
    t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ∧ exitOf t = exitOf s

theorem SeatSettled.refl {pq : .pq ≤ fork} (s : BeaconState preset fork) : SeatSettled pq s s :=
  ⟨rfl, UInt64.le_refl _, rfl⟩

theorem SeatSettled.trans {pq : .pq ≤ fork} {s m t : BeaconState preset fork}
    (one : SeatSettled pq s m) (two : SeatSettled pq m t) : SeatSettled pq s t :=
  ⟨two.1.trans one.1, UInt64.le_trans one.2.1 two.2.1, two.2.2.trans one.2.2⟩

theorem SeatSettled.of_move {config : Config} {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei} {b : Epoch}
    (moved : moveToAttestingSet config s pq index balance = .ok (t, b)) : SeatSettled pq s t :=
  let ⟨_, earliest, booked, _, slot⟩ := moveToAttestingSet_records moved
  ⟨slot, earliest ▸ booked, (moveToAttestingSet_keeps moved).2.1⟩

theorem SeatSettled.of_replace {config : Config} {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {replaced index : ValidatorIndex} {balance : Gwei}
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    SeatSettled pq s t := by
  obtain ⟨m, b, recs, moved, rfl⟩ := replaceAttestingValidator_move replace
  have h := SeatSettled.of_move moved
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The moves of the seat updates settle, and append records. -/
theorem moves_settled {config : Config} {pq : .pq ≤ fork} {l : List ValidatorIndex}
    {w t : BeaconState preset fork}
    (ok : l.foldlM (init := w) (fun state index => do
          let seatBalance ← getSeatEffectiveBalance state index
          return (← moveToAttestingSet config state pq index seatBalance).1) = .ok t) :
    SeatSettled pq w t ∧ ∃ extra, records t pq = records w pq ++ extra := by
  refine foldlM_ok_rel
    (fun a b => SeatSettled pq a b ∧ ∃ extra, records b pq = records a pq ++ extra)
    (fun _ => ⟨.refl _, [], by simp⟩) (fun one two => ⟨one.1.trans two.1, ?_⟩)
    (fun a index b step => ?_) ok
  · obtain ⟨e1, h1⟩ := one.2
    obtain ⟨e2, h2⟩ := two.2
    exact ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc]⟩
  · simp only [bind_ok_iff] at step
    obtain ⟨_, -, ⟨m, bk⟩, movedOk, last⟩ := step
    simp only [pure, Except.pure, Except.ok.injEq] at last
    subst last
    exact ⟨.of_move movedOk, _, (moveToAttestingSet_records movedOk).1⟩

/-- The replacements of the seat updates settle. -/
theorem replaces_settled {config : Config} {pq : .pq ≤ fork}
    {ps : List (ValidatorIndex × ValidatorIndex)} {w t : BeaconState preset fork}
    (ok : ps.foldlM (init := w) (fun state (index, replaced) => do
          let seatBalance ← getSeatEffectiveBalance state index
          replaceAttestingValidator config state pq replaced index seatBalance) = .ok t) :
    SeatSettled pq w t := by
  refine foldlM_ok_rel (SeatSettled pq) SeatSettled.refl (fun one two => one.trans two)
    (fun a p b step => ?_) ok
  obtain ⟨n, d⟩ := p
  obtain ⟨_, -, replace⟩ := bind_ok_iff.mp step
  exact .of_replace replace

/-- The moves of the seat updates, of distinct validators with no record that stay after the
current epoch, into free seats, keep the records counted. -/
theorem moves_counted {config : Config} {c : Nat} {pq : .pq ≤ fork} :
    ∀ (l : List ValidatorIndex) (w t : BeaconState preset fork),
      (getCurrentEpoch w).toNat = c → RecordsCountedAt config c w pq → l.Nodup →
      (∀ n ∈ l, n ∉ (records w pq).map (·.validatorIndex) ∧ c < exitOf w n) →
      count (holder (exitOf w) c) (records w pq) + l.length ≤ config.MAX_ACTIVE_VALIDATORS.toNat →
      l.foldlM (init := w) (fun state index => do
          let seatBalance ← getSeatEffectiveBalance state index
          return (← moveToAttestingSet config state pq index seatBalance).1) = .ok t →
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH →
      RecordsCountedAt config c t pq
  | [], w, t, _, holds, _, _, _, ok, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact holds
  | n :: rest, w, t, epoch, holds, nodup, fresh, room, ok, far => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, ok⟩ := ok
    obtain ⟨_, -, ⟨m', b⟩, movedOk, last⟩ := step
    simp only [pure, Except.pure, Except.ok.injEq] at last
    subst last
    obtain ⟨nFresh, nStays⟩ := fresh n List.mem_cons_self
    have restSettled := (moves_settled ok).1
    have settled := SeatSettled.of_move movedOk
    obtain ⟨appended, bEq, -⟩ := moveToAttestingSet_records movedOk
    have notFar : b ≠ FAR_FUTURE_EPOCH := bEq ▸ ne_far_of_le restSettled.2.1 far
    simp only [List.length_cons] at room
    have mHolds := holds.move epoch nFresh (by omega) nStays notFar movedOk
    have nodup' := List.nodup_cons.mp nodup
    have one : count (holder (exitOf w) c) [(⟨n, b, FAR_FUTURE_EPOCH⟩ : AttesterRecord)] = 1 := by
      simp [count, holder, seat, nStays]
    refine moves_counted rest m' t (by simp only [getCurrentEpoch, settled.1]; exact epoch) mHolds
      nodup'.2 (fun x member => ⟨?_, ?_⟩) ?_ ok far
    · rw [appended, List.map_append, List.mem_append]
      rintro (old | new)
      · exact (fresh x (List.mem_cons_of_mem _ member)).1 old
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at new
        exact nodup'.1 (new ▸ member)
    · rw [settled.2.2]; exact (fresh x (List.mem_cons_of_mem _ member)).2
    · rw [settled.2.2, appended]
      unfold count at one room ⊢
      rw [List.countP_append, one]
      omega

/-- An element of a list at another validator than position `k` survives a write at `k`. -/
theorem mem_set_of_ne_index {rs : List AttesterRecord} {k : Nat} (hk : k < rs.length)
    {y r : AttesterRecord} (member : r ∈ rs) (other : r.validatorIndex ≠ rs[k].validatorIndex) :
    r ∈ rs.set k y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem member
  have jk : k ≠ j := fun same => other (by subst same; rfl)
  have e : (rs.set k y)[j]'(by simpa using hj) = rs[j] := by
    rw [List.getElem_set]; simp [jk]
  exact e ▸ List.getElem_mem _

/-- The replacements of the seat updates, of distinct attesting seat records whose validators are
not exiting, by distinct validators with no record that stay after the current epoch, keep the
records counted. -/
theorem replaces_counted {config : Config} {c : Nat} {pq : .pq ≤ fork}
    (below : c < FAR_FUTURE_EPOCH.toNat) :
    ∀ (ps : List (ValidatorIndex × ValidatorIndex)) (w t : BeaconState preset fork),
      (getCurrentEpoch w).toNat = c → RecordsCountedAt config c w pq →
      (ps.map Prod.fst).Nodup → (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, p.1 ∉ (records w pq).map (·.validatorIndex) ∧ c < exitOf w p.1) →
      (∀ p ∈ ps, (∃ r ∈ records w pq, r.validatorIndex = p.2 ∧ seat r ∧
        r.attesterActivationEpoch.toNat ≤ c) ∧ exitOf w p.2 = FAR_FUTURE_EPOCH.toNat) →
      ps.foldlM (init := w) (fun state (index, replaced) => do
          let seatBalance ← getSeatEffectiveBalance state index
          replaceAttestingValidator config state pq replaced index seatBalance) = .ok t →
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH →
      RecordsCountedAt config c t pq
  | [], w, t, _, holds, _, _, _, _, ok, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact holds
  | (n, d) :: rest, w, t, epoch, holds, nodupF, nodupS, fresh, displaceable, ok, far => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, ok⟩ := ok
    obtain ⟨_, -, replace⟩ := step
    obtain ⟨nFresh, nStays⟩ := fresh (n, d) List.mem_cons_self
    obtain ⟨⟨r, member, named, seated, attesting⟩, notExiting⟩ :=
      displaceable (n, d) List.mem_cons_self
    have settled := SeatSettled.of_replace replace
    have mHolds := holds.replace epoch nFresh nStays member named seated attesting notExiting
      below replace (ne_far_of_le (replaces_settled ok).2.1 far)
    obtain ⟨b, k, hk, found, written, -⟩ :=
      replaceAttestingValidator_records nFresh (List.mem_map.mpr ⟨r, member, named⟩) replace
    have atK : (records w pq)[k].validatorIndex = d := by
      obtain ⟨_, h, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      simpa using h
    have mIdx : (records m pq).map (·.validatorIndex) =
        (records w pq).map (·.validatorIndex) ++ [n] := by
      rw [written, List.map_append]
      congr 1
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_map, List.getElem_set]
      split <;> simp_all
    simp only [List.map_cons] at nodupF nodupS
    have nodupF' := List.nodup_cons.mp nodupF
    have nodupS' := List.nodup_cons.mp nodupS
    refine replaces_counted below rest m t (by simp only [getCurrentEpoch, settled.1]; exact epoch)
      mHolds nodupF'.2 nodupS'.2 (fun p inRest => ⟨?_, ?_⟩) (fun p inRest => ⟨?_, ?_⟩) ok far
    · rw [mIdx, List.mem_append]
      rintro (old | new)
      · exact (fresh p (List.mem_cons_of_mem _ inRest)).1 old
      · simp only [List.mem_singleton] at new
        exact nodupF'.1 (List.mem_map.mpr ⟨p, inRest, new⟩)
    · rw [settled.2.2]; exact (fresh p (List.mem_cons_of_mem _ inRest)).2
    · obtain ⟨⟨r', member', named', seated', attesting'⟩, -⟩ :=
        displaceable p (List.mem_cons_of_mem _ inRest)
      refine ⟨r', ?_, named', seated', attesting'⟩
      rw [written]
      refine List.mem_append_left _ (mem_set_of_ne_index hk member' ?_)
      rw [named', atK]
      exact fun same => nodupS'.1 (List.mem_map.mpr ⟨p, inRest, same⟩)
    · rw [settled.2.2]; exact (displaceable p (List.mem_cons_of_mem _ inRest)).2

/-- A seat candidate is not exiting. -/
theorem exitOf_of_seatCandidate {u : BeaconState preset fork} {pq : .pq ≤ fork}
    {n : ValidatorIndex} (cand : isSeatCandidate u pq n = true) :
    exitOf u n = FAR_FUTURE_EPOCH.toNat := by
  unfold isSeatCandidate at cand
  split at cand
  · simp at cand
  rename_i v read
  simp only [Bool.and_eq_true, beq_iff_eq] at cand
  rw [exitOf_of_getElem? read, cand.1.1]

/-- Counted records have no more holders after the current epoch than seat holders. -/
theorem count_holder_le_seatHolders {config : Config} {c : Nat} {u : BeaconState preset fork}
    {pq : .pq ≤ fork} (holds : RecordsCountedAt config c u pq)
    (epoch : (getCurrentEpoch u).toNat = c) :
    count (holder (exitOf u) c) (records u pq) ≤ (getSeatHolders u pq).length := by
  unfold getSeatHolders
  change _ ≤ ((records u pq).map (·.validatorIndex) |>.filter (hasSeat u pq)).length
  rw [List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun r member held => ?_
  simp only [decide_eq_true_eq] at held
  obtain ⟨v, read, -⟩ := holds.activated r member
  obtain ⟨seated, after⟩ := held
  rw [exitOf_of_getElem? read] at after
  have late : getCurrentEpoch u < v.exitEpoch := UInt64.lt_iff_toNat_lt.mpr (by omega)
  unfold seat at seated
  simp [Function.comp, hasSeat, getAttesterRecord?_of_unique holds.unique member, read, seated,
    late]

/-- The kept indices of a `filterMapM` that tags each kept item with it are a sublist of its
list. -/
theorem filterMapM_loop_sublist {α β ε : Type} {f : α → Except ε (Option (β × α))}
    (keeps : ∀ x y, f x = .ok (some y) → y.2 = x) :
    ∀ (as : List α) (bs out : List (β × α)), List.filterMapM.loop f as bs = .ok out →
      (out.map Prod.snd).Sublist ((bs.map Prod.snd).reverse ++ as)
  | [], bs, out, ok => by
    simp only [List.filterMapM.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp [List.map_reverse]
  | a :: as, bs, out, ok => by
    simp only [List.filterMapM.loop, bind_ok_iff] at ok
    obtain ⟨o, fa, rest⟩ := ok
    cases o with
    | none =>
      exact (filterMapM_loop_sublist keeps as bs out rest).trans
        (List.Sublist.append_left (List.sublist_cons_self a as) _)
    | some y =>
      have := filterMapM_loop_sublist keeps as (y :: bs) out rest
      simpa [List.append_assoc, keeps a y fa] using this

/-- The second items of a zip are distinct when the second list is. -/
theorem nodup_map_snd_zip {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₂.Nodup → ((l₁.zip l₂).map Prod.snd).Nodup
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: as, b :: bs, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, nodup_map_snd_zip as bs (List.nodup_cons.mp h).2⟩
    obtain ⟨p, mp, same⟩ := List.mem_map.mp m
    exact (List.nodup_cons.mp h).1 (same ▸ (List.of_mem_zip mp).2)

/-- From PQ, the seat updates are a step of the epoch processing. -/
theorem processSeatUpdates_countStep {config : Config} {c : Nat} {u t : BeaconState preset fork}
    {pq : .pq ≤ fork} (indexable : u.validators.data.size ≤ 2 ^ 64)
    (below : c < FAR_FUTURE_EPOCH.toNat) (ok : processSeatUpdates config u pq = .ok t) :
    CountStep config c pq u t := by
  unfold processSeatUpdates at ok
  obtain ⟨churn, -, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact .refl _
  obtain ⟨outside, outsideOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, movedOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨mSettled, extra, mRecords⟩ := moves_settled movedOk
  have tSettled := replaces_settled ok
  refine ⟨tSettled.1.trans mSettled.1, UInt64.le_trans mSettled.2.1 tSettled.2.1,
    fun epoch holds far => ?_⟩
  have live : getCurrentEpoch u < FAR_FUTURE_EPOCH := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have unique : Unique (records u pq) := holds.unique pq
  have held := holds.follow
  have idx : getAttesterIndices u pq = (records u pq).map (·.validatorIndex) := rfl
  have holderIff : ∀ n, n ∈ getSeatHolders u pq ↔
      n ∈ (records u pq).map (·.validatorIndex) ∧ hasSeat u pq n = true := fun n => by
    unfold getSeatHolders
    rw [List.mem_filter, idx]
  -- A newcomer has no record, and does not exit.
  have fresh : ∀ n ∈ (getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·), n ∉ (records u pq).map (·.validatorIndex) := by
    intro n member inIdx
    rw [List.mem_filter] at member
    obtain ⟨top, notHolder⟩ := member
    have notHolder : n ∉ getSeatHolders u pq := by simpa using notHolder
    have cand := isSeatCandidate_of_top top
    unfold isSeatCandidate at cand
    split at cand
    · simp at cand
    rename_i v read
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at cand
    obtain ⟨⟨exitFar, -⟩, (seat | refill) | ⟨-, eligible⟩⟩ := cand
    · exact notHolder ((holderIff n).mpr ⟨inIdx, seat⟩)
    · unfold isRefillCandidate at refill
      rw [read] at refill
      simp at refill
      exact refill.1.1.2 (idx ▸ inIdx)
    · obtain ⟨r, member, rfl⟩ := List.mem_map.mp inIdx
      unfold isEligibleForActivation at eligible
      simp only [Bool.and_eq_true, beq_iff_eq] at eligible
      obtain ⟨w, read', far'⟩ := held r member
      obtain rfl := Option.some.inj (read'.symm.trans read)
      have seated := (far' eligible.2).2
      apply notHolder ((holderIff _).mpr ⟨inIdx, ?_⟩)
      unfold hasSeat
      rw [getAttesterRecord?_of_unique (fun _ => unique) member, read]
      simp [seated, exitFar, live]
  have stays : ∀ n ∈ (getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·), c < exitOf u n := fun n member => by
    rw [exitOf_of_seatCandidate (isSeatCandidate_of_top (List.mem_filter.mp member).1)]
    exact below
  have nodupNew : ((getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·)).Nodup := (getTopSeatCandidates_nodup indexable).filter _
  have room := count_holder_le_seatHolders holds epoch
  have cap := holds.counted.holders
  have mHolds := moves_counted _ u moved epoch holds (nodupNew.sublist (List.take_sublist _ _))
    (fun n m => ⟨fresh n (List.mem_of_mem_take m), stays n (List.mem_of_mem_take m)⟩)
    (by have := List.length_take_le (config.MAX_ACTIVE_VALIDATORS.toNat -
          min (getSeatHolders u pq).length config.MAX_ACTIVE_VALIDATORS.toNat)
          ((getTopSeatCandidates config u pq).filter (!(getSeatHolders u pq).contains ·))
        omega)
    movedOk (ne_far_of_le tSettled.2.1 far)
  obtain ⟨-, -, -, -, mIdx, -⟩ := moves_follow _ u moved
    (nodupNew.sublist (List.take_sublist _ _)) (fun n m => fresh n (List.mem_of_mem_take m))
    unique held movedOk
  have apart : ∀ k, ∀ a ∈ ((getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·)).take k, ∀ b ∈ ((getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·)).drop k, a ≠ b := fun k => by
    have := List.take_append_drop k ((getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·))
    rw [← this] at nodupNew
    exact (List.nodup_append.mp nodupNew).2.2
  -- The displaced holders are distinct: each is a holder, kept once.
  have keeps : ∀ (x : ValidatorIndex) (y : Gwei × ValidatorIndex),
      (do
        let validator ← getValidator u x
        if validator.exitEpoch == FAR_FUTURE_EPOCH &&
            isAttestingValidator u pq x (getCurrentEpoch u) then
          return some (validator.effectiveBalance, x)
        else return none : Except AccessorError (Option (Gwei × ValidatorIndex))) =
        .ok (some y) → y.2 = x := fun x y fx => by
    obtain ⟨v, -, fx⟩ := bind_ok_iff.mp fx
    split at fx
    · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at fx
      rw [← fx]
    · simp [pure, Except.pure] at fx
  have holdersNodup : ((getSeatHolders u pq).filter
      (!(getTopSeatCandidates config u pq).contains ·)).Nodup := (unique.filter _).filter _
  have outsideSub := filterMapM_loop_sublist keeps _ [] outside outsideOk
  simp only [List.map_nil, List.reverse_nil, List.nil_append] at outsideSub
  refine replaces_counted below _ moved t
    (by simp only [getCurrentEpoch, mSettled.1]; exact epoch) mHolds
    (nodup_map_fst_zip _ _ (nodupNew.sublist (List.drop_sublist _ _)))
    (nodup_map_snd_zip _ _ (((List.mergeSort_perm outside _).map Prod.snd).nodup_iff.mpr
      (holdersNodup.sublist outsideSub))) (fun p member => ⟨?_, ?_⟩)
    (fun p member => ?_) ok far
  · have first := (List.of_mem_zip member).1
    rw [mIdx, List.mem_append]
    rintro (old | taken)
    · exact fresh p.1 (List.mem_of_mem_drop first) old
    · exact apart _ _ taken _ first rfl
  · rw [mSettled.2.2]
    exact stays p.1 (List.mem_of_mem_drop (List.of_mem_zip member).1)
  · have second := (List.of_mem_zip member).2
    obtain ⟨e, inSorted, same⟩ := List.mem_map.mp second
    rw [List.mem_mergeSort] at inSorted
    obtain ⟨x, inHolders, fx⟩ := mem_of_filterMapM_ok outsideOk e inSorted
    obtain ⟨v, found, fx⟩ := bind_ok_iff.mp fx
    have read := getValidator_eq_ok_iff.mp found
    split at fx
    · rename_i cond
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at fx
      subst fx
      subst same
      simp only [Bool.and_eq_true, beq_iff_eq] at cond
      have seated := ((holderIff _).mp (List.mem_filter.mp inHolders).1).2
      obtain ⟨r, inU, named, seat', act⟩ := displaceable_facts cond.2 seated
      refine ⟨⟨r, by rw [mRecords]; exact List.mem_append_left _ inU, named, seat',
        epoch ▸ UInt64.le_iff_toNat_le.mp act⟩, ?_⟩
      rw [mSettled.2.2, exitOf_of_getElem? read, cond.1]
    · simp [pure, Except.pure] at fx

/-! ## An epoch -/

/-- From PQ, the registry updates keep the counting invariant of the previous epoch.

They keep the slot and never lower the end of the consolidation queue.

From b002504af they only set eligibility epochs and eject.

The prune that moves the invariant runs in the seat pass. -/
theorem processRegistryUpdates_counted {config : Config} {s t : BeaconState preset fork}
    (pq : .pq ≤ fork) (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (computed : processRegistryUpdates config s = .ok t) :
    t.slot = s.slot ∧ s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ∧
    (RecordsCountedAt config ((getCurrentEpoch s).toNat - 1) s pq →
      RecordsCountedAt config ((getCurrentEpoch s).toNat - 1) t pq) := by
  simp only [processRegistryUpdates, pq, ↓reduceIte] at computed
  have below : (getCurrentEpoch s).toNat < FAR_FUTURE_EPOCH.toNat := UInt64.lt_iff_toNat_lt.mp live
  -- Each entry update is calm at the current epoch, so at the one before it too.
  have pass : CalmStep ((getCurrentEpoch s).toNat - 1) pq s t ∧ t.slot = s.slot :=
    foldlM_ok_rel (fun a b => getCurrentEpoch a = getCurrentEpoch s →
        CalmStep ((getCurrentEpoch s).toNat - 1) pq a b ∧ b.slot = a.slot)
      (fun _ _ => ⟨.refl _, rfl⟩)
      (fun {a m _} one two current => by
        have first := one current
        have same : getCurrentEpoch m = getCurrentEpoch s := by
          rw [← current]; simp only [getCurrentEpoch, first.2]
        have second := two same
        exact ⟨first.1.trans second.1, second.2.trans first.2⟩)
      (fun a _ _ ok current =>
        let ⟨calm, slot⟩ := CalmStep.of_updateRegistryEntryElectra pq ok (by rw [current])
        ⟨calm.mono (Nat.sub_le _ 1), slot⟩) computed rfl
  exact ⟨pass.2, pass.1.earliest, fun holds => holds.calm pass.1 (by omega)⟩

/-- From PQ, a stage other than the seat pass keeps the slot and the registry indexable.

It never lowers the end of the consolidation queue.

It keeps the invariant of the previous epoch. -/
private theorem stage_counted_previous {config : Config} {checks : SignatureChecks}
    {k : EpochStage} {a b : BeaconState preset fork} (pq : .pq ≤ fork) (seats : k ≠ .seats)
    (ok : EpochStage.action config checks k a = .ok b) :
    b.slot = a.slot ∧ a.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤
      b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ∧
    (a.validators.data.size ≤ 2 ^ 64 → b.validators.data.size ≤ 2 ^ 64) ∧
    (getCurrentEpoch a < FAR_FUTURE_EPOCH →
      RecordsCountedAt config ((getCurrentEpoch a).toNat - 1) a pq →
      RecordsCountedAt config ((getCurrentEpoch a).toNat - 1) b pq) := by
  have edge := EpochStage.action_cases.mp ok
  by_cases registry : k = .registry
  · subst registry
    simp only [EpochStage.Edge] at edge
    have size : b.validators.data.size = a.validators.data.size := by
      have pass := edge
      simp only [processRegistryUpdates, pq, ↓reduceIte] at pass
      exact foldlM_ok_rel
        (fun a b : BeaconState preset fork => b.validators.data.size = a.validators.data.size)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ _ _ step => size_updateRegistryEntryElectra step) pass
    refine ⟨?_, ?_, fun small => size ▸ small, fun live holds =>
      (processRegistryUpdates_counted pq live edge).2.2 holds⟩
    · -- The pass writes only validators.
      have pass := edge
      simp only [processRegistryUpdates, pq, ↓reduceIte] at pass
      exact foldlM_ok_rel (fun a b : BeaconState preset fork => b.slot = a.slot)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ _ _ step => (ActivityStep.of_updateRegistryEntryElectra pq step).slot) pass
    · have pass := edge
      simp only [processRegistryUpdates, pq, ↓reduceIte] at pass
      exact (foldlM_ok_rel (fun a b : BeaconState preset fork =>
          (getCurrentEpoch a).toNat = (getCurrentEpoch a).toNat →
          CalmStep 0 pq a b)
        (fun _ _ => .refl _) (fun one two h => (one h).trans (two rfl))
        (fun a' _ _ step _ => (CalmStep.of_updateRegistryEntryElectra pq step rfl).1.mono
          (Nat.zero_le _)) pass rfl).earliest
  have quiet : RecordsQuietStep a b := by
    by_cases deposits : k = .pendingDeposits
    · subst deposits
      exact edge.quiet_pendingDeposits pq
    · exact edge.quietStep ⟨registry, deposits⟩ seats
  refine ⟨quiet.slot, by rw [quiet.earliest]; exact UInt64.le_refl _, ?_,
    fun live holds => holds.quiet quiet (by
      have := UInt64.lt_iff_toNat_lt.mp live
      omega)⟩
  -- The registry grows only by the deposits, each of which joins a registry below `2^64`.
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
    simp only [EpochStage.Edge, electra, processPendingDepositsAtFork, ↓reduceDIte] at edge
    exact processPendingDeposits_of
      (fun a b : BeaconState preset fork =>
        a.validators.data.size ≤ 2 ^ 64 → b.validators.data.size ≤ 2 ^ 64)
      (fun _ => id) (fun one two => two ∘ one)
      (fun applied => applyPendingDeposit_of
        (fun a b : BeaconState preset fork =>
          a.validators.data.size ≤ 2 ^ 64 → b.validators.data.size ≤ 2 ^ 64)
        (fun _ => id) (fun one two => two ∘ one)
        (fun raised => by rw [increaseBalance_validators raised]; exact id)
        (fun added _ => by
          have lt := addValidatorToRegistry_size_lt added
          rw [addValidatorToRegistry_validators_eq_push added, Array.size_push]
          omega)
        (fun _ _ _ _ => id) applied)
      (fun _ _ _ => id) edge
  by_cases consolidations : k = .pendingConsolidations
  · subst consolidations
    simp only [EpochStage.Edge] at edge
    split at edge
    · intro small
      have each := (processPendingConsolidations_kept edge).1.2.2 (2 ^ 64)
      refine Nat.le_of_not_lt fun inside => ?_
      have outside : a.validators.data[2 ^ 64]? = none := Array.getElem?_eq_none (by omega)
      rw [outside, Array.getElem?_eq_getElem inside] at each
      simp at each
    · subst edge
      exact id
  by_cases balances : k = .effectiveBalances
  · subst balances
    simp only [EpochStage.Edge] at edge
    have same := processEffectiveBalanceUpdates_induction
      (fun u : BeaconState preset fork => u.validators.data.size = a.validators.data.size)
      (fun current index next held update => by
        unfold updateEffectiveBalance at update
        obtain ⟨v, found, update⟩ := bind_ok_iff.mp update
        obtain ⟨_, -, update⟩ := bind_ok_iff.mp update
        obtain ⟨_, -, set⟩ := bind_ok_iff.mp update
        rw [(sameSizes_setValidatorAt (liftAccessor_ok.mp set)).1]
        exact held)
      rfl edge
    rw [same]
    exact id
  obtain ⟨-, validators, -, -⟩ :=
    edge.attesterRecords ⟨registry, deposits, consolidations, balances⟩ seats
  rw [validators]
  exact id

/-- From PQ, an epoch moves the counting invariant from the previous epoch to the current one.

It keeps the slot and never lowers the end of the consolidation queue.

The stages up to the seat pass keep the invariant of the previous epoch.

The prune of the seat pass moves it, and the stages after keep it at the current epoch. -/
theorem processEpoch_counted {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} (pq : .pq ≤ fork) (indexable : s.RegistryIndexable)
    (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) :
    t.slot = s.slot ∧ s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ∧
    (RecordsCountedAt config ((getCurrentEpoch s).toNat - 1) s pq →
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH →
      RecordsCountedAt config (getCurrentEpoch s).toNat t pq) := by
  have below : (getCurrentEpoch s).toNat < FAR_FUTURE_EPOCH.toNat := UInt64.lt_iff_toNat_lt.mp live
  obtain ⟨before, next, head, seatsStep, tail⟩ := processEpoch_cut .seats computed
  have headStep := head.transport (fun a b => b.slot = a.slot ∧
      a.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤
        b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ∧
      (a.validators.data.size ≤ 2 ^ 64 → b.validators.data.size ≤ 2 ^ 64) ∧
      (getCurrentEpoch a < FAR_FUTURE_EPOCH →
        RecordsCountedAt config ((getCurrentEpoch a).toNat - 1) a pq →
        RecordsCountedAt config ((getCurrentEpoch a).toNat - 1) b pq))
    (fun _ => ⟨rfl, UInt64.le_refl _, id, fun _ holds => holds⟩)
    (fun {a m b} one two => by
      have same : getCurrentEpoch m = getCurrentEpoch a := by
        simp only [getCurrentEpoch, one.1]
      refine ⟨two.1.trans one.1, UInt64.le_trans one.2.1 two.2.1, two.2.2.1 ∘ one.2.2.1,
        fun live holds => ?_⟩
      have mid := one.2.2.2 live holds
      rw [← same] at mid ⊢
      exact two.2.2.2 (same ▸ live) mid)
    (fun k member a b ok =>
      stage_counted_previous pq (by rintro rfl; exact absurd member (by decide)) ok)
  have bEpoch : getCurrentEpoch before = getCurrentEpoch s := by
    simp only [getCurrentEpoch, headStep.1]
  -- The seat pass: the prune moves the invariant, the seat updates and the exits keep it.
  have seatStep : next.slot = before.slot ∧
      before.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤
        next.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ∧
      (RecordsCountedAt config ((getCurrentEpoch s).toNat - 1) before pq →
        next.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH →
        RecordsCountedAt config (getCurrentEpoch s).toNat next pq) := by
    have edge := EpochStage.action_cases.mp seatsStep
    simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
    obtain ⟨pruned, seated, prunedOk, seatedOk, exited⟩ := edge
    obtain ⟨-, -, pEarliest, pSlot, pValidators⟩ := pruneAttesterRecords_records prunedOk
    have pEpoch : getCurrentEpoch pruned = getCurrentEpoch s := by
      rw [← bEpoch]; simp only [getCurrentEpoch, pSlot]
    have seatCount : CountStep config (getCurrentEpoch s).toNat pq pruned seated :=
      processSeatUpdates_countStep
        (by rw [pValidators]; exact headStep.2.2.1 indexable) below seatedOk
    have exitCount : CountStep config (getCurrentEpoch s).toNat pq seated next :=
      let ⟨calm, slot⟩ := CalmStep.of_exitUnseatedEntrants (pq := pq) exited
      .of_calm calm slot below
    have after := seatCount.trans exitCount
    refine ⟨after.1.trans pSlot, by rw [← pEarliest]; exact after.2.1, fun holds far => ?_⟩
    have moved := (bEpoch ▸ holds : RecordsCountedAt config
      ((getCurrentEpoch before).toNat - 1) before pq).prune prunedOk
    rw [bEpoch] at moved
    exact after.2.2 (by rw [pEpoch]) moved far
  -- After the seat pass every stage is quiet.
  have tailStep : CountStep config (getCurrentEpoch s).toNat pq next t :=
    tail.transport (CountStep config (getCurrentEpoch s).toNat pq) CountStep.refl
      (fun one two => one.trans two) fun k member a b ok =>
        .of_quiet ((EpochStage.action_cases.mp ok).quietStep
          ⟨by rintro rfl; exact absurd member (by decide),
            by rintro rfl; exact absurd member (by decide)⟩
          (by rintro rfl; exact absurd member (by decide))) below
  have nEpoch : getCurrentEpoch next = getCurrentEpoch s := by
    rw [← bEpoch]; simp only [getCurrentEpoch, seatStep.1]
  refine ⟨tailStep.1.trans (seatStep.1.trans headStep.1),
    UInt64.le_trans headStep.2.1 (UInt64.le_trans seatStep.2.1 tailStep.2.1),
    fun holds far => ?_⟩
  have atSeats := headStep.2.2.2 live holds
  have atNext := seatStep.2.2 atSeats (ne_far_of_le tailStep.2.1 far)
  exact tailStep.2.2 (by rw [nEpoch]) atNext far

/-! ## A slot -/

/-- A step that keeps the records, the registry and the end of the consolidation queue keeps
them counted. -/
theorem RecordsCountedAt.of_same {config : Config} {c : Nat} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} (holds : RecordsCountedAt config c s pq)
    (recs : t.attesterRecords = s.attesterRecords) (validators : t.validators = s.validators)
    (earliest : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch) :
    RecordsCountedAt config c t pq := by
  have same : records t pq = records s pq := by simp [records, recs]
  have exits : exitOf t = exitOf s := by unfold exitOf; rw [validators]
  refine ⟨fun pq' => ?_, fun r member => ?_, fun r member => ?_, ?_⟩
  · unfold getAttesterIndices; rw [recs]; exact holds.unique pq'
  · rw [validators]; exact holds.inRegistry r (same ▸ member)
  · rw [validators]; exact holds.activated r (same ▸ member)
  · rw [same, earliest, exits]; exact holds.counted

/-- From PQ, a slot keeps the attester records well formed once the end of the consolidation
queue after it is below `FAR_FUTURE_EPOCH`: the count is kept only while the last booking is not
`FAR_FUTURE_EPOCH`. -/
theorem RecordsWellFormed.of_advanceSlot {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} (wf : RecordsWellFormed config s pq)
    (indexable : s.RegistryIndexable)
    (far : t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t) : RecordsWellFormed config t pq := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cValidators : run.cached.validators = s.validators := by rw [cachedEq]
  have cSlot : run.cached.slot = s.slot := by rw [cachedEq]
  have cEpoch : getCurrentEpoch run.cached = getCurrentEpoch s := by
    simp only [getCurrentEpoch, cSlot]
  have cHolds : RecordsCountedAt config ((getCurrentEpoch run.cached).toNat - 1) run.cached pq := by
    rw [cEpoch]
    exact wf.countedAt.of_same (by rw [cachedEq]) cValidators (by rw [cachedEq])
  have cIndexable : run.cached.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable at indexable ⊢; rw [cValidators]; exact indexable
  have sum : run.next.toNat = run.cached.slot.toNat + 1 := by rw [cSlot]; exact run.next_toNat
  -- The slot is below the largest, since its successor fits, so the epoch is too.
  have live : getCurrentEpoch run.cached < FAR_FUTURE_EPOCH := by
    have bound := run.next.toNat_lt
    rw [UInt64.lt_iff_toNat_lt]
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
    have := Nat.div_le_self run.cached.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    change _ < 2 ^ 64 - 1
    omega
  apply RecordsCountedAt.wellFormed
  rcases epochIfLast_cases run.epochedOk with ⟨boundary, epochOk⟩ | ⟨inside, same⟩
  · have next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch run.cached).toNat + 1 := by
      simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
      exact nextSlot_epoch_of_boundary sum boundary
    rw [next, Nat.add_sub_cancel]
    exact ((processEpoch_counted pq cIndexable live epochOk).2.2 cHolds far).of_same rfl rfl rfl
  · have next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch run.cached).toNat := by
      simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
      exact nextSlot_epoch_of_inside sum inside
    rw [next]
    exact cHolds.of_same (show run.epoched.attesterRecords = _ by rw [same])
      (show run.epoched.validators = _ by rw [same])
      (show run.epoched.earliestConsolidationEpoch = _ by rw [same])

/-- From PQ, a slot never lowers the end of the consolidation queue. -/
theorem advanceSlot_earliest_le {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} (pq : .pq ≤ fork) (indexable : s.RegistryIndexable)
    (computed : advanceSlot config checks s = .ok t) :
    s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cEarliest : run.cached.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
    rw [cachedEq]
  have cIndexable : run.cached.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable at indexable ⊢
    rw [show run.cached.validators = s.validators by rw [cachedEq]]
    exact indexable
  have live : getCurrentEpoch run.cached < FAR_FUTURE_EPOCH := by
    have sum : run.next.toNat = run.cached.slot.toNat + 1 := by
      rw [show run.cached.slot = s.slot by rw [cachedEq]]; exact run.next_toNat
    have bound := run.next.toNat_lt
    rw [UInt64.lt_iff_toNat_lt]
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
    have := Nat.div_le_self run.cached.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    change _ < 2 ^ 64 - 1
    omega
  rw [← cEarliest]
  rcases epochIfLast_cases run.epochedOk with ⟨-, epochOk⟩ | ⟨-, same⟩
  · exact (processEpoch_counted pq cIndexable live epochOk).2.1
  · change _ ≤ run.epoched.earliestConsolidationEpoch _
    rw [same]
    exact UInt64.le_refl _

/-- No fork follows PQ. -/
theorem fork_le_pq (f : Base.Fork) : f ≤ .pq := by cases f <;> decide

/-- From PQ, a step of a chain never lowers the end of the consolidation queue. -/
theorem ChainStep.earliest_le {config : Config} {checks : SignatureChecks}
    {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    (holds : Invariant x.state) (pqx : .pq ≤ x.fork) (pqy : .pq ≤ y.fork) :
    x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pqx) ≤
      y.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pqy) := by
  cases step with
  | block engine signed _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact earliestLe_processBlock pqx blockRun.processedOk
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    cases processUpgrades_eq_of_fork_le upgraded (Nat.le_trans (fork_le_pq _) pqx)
    exact advanceSlot_earliest_le pqx holds.registryIndexable advancedOk

/-- An upgrade keeps the records well formed: only the upgrade to PQ reaches PQ. -/
theorem RecordsWellFormed.of_upgradeNext {config : Config} {checks : SignatureChecks}
    {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    ∀ pq, RecordsWellFormed config post.val.state pq := by
  intro pq
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_upgradeToPq upgraded
  case pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    first
      | (obtain ⟨_, -, rfl⟩ := computed; exact absurd pq (by dsimp only; decide))
      | cases computed

/-- The upgrades of a slot keep the records well formed. -/
theorem RecordsWellFormed.of_processUpgrades {config : Config} {checks : SignatureChecks}
    {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    (∀ pq : .pq ≤ forked.fork, RecordsWellFormed config forked.state pq) →
      ∀ pq : .pq ≤ after.fork, RecordsWellFormed config after.state pq := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked _ more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    exact fun _ => more next rest (RecordsWellFormed.of_upgradeNext nextOk)
  | case2 forked _ =>
    cases computed
    exact id

/-! ## A chain and a run -/

/-- One step of a chain keeps the attester records well formed, once the end of the
consolidation queue after it is below `FAR_FUTURE_EPOCH`. The step that crosses into PQ writes
well-formed records. -/
theorem ChainStep.recordsWellFormed {config : Config} {checks : SignatureChecks}
    {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    (holds : Invariant x.state) (pq : .pq ≤ y.fork)
    (wf : x.fork < .pq ∨ ∃ pqx, RecordsWellFormed config x.state pqx)
    (booked : y.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠
      FAR_FUTURE_EPOCH) :
    RecordsWellFormed config y.state pq := by
  cases step with
  | block engine signed _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    rcases wf with early | ⟨_, wf⟩
    · exact absurd pq (Nat.not_le_of_lt early)
    · exact wf.of_processBlock blockRun.processedOk
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    rcases wf with early | ⟨pqx, wf⟩
    · exact RecordsWellFormed.of_processUpgrades upgraded
        (fun pq' => absurd pq' (Nat.not_le_of_lt early)) pq
    · cases processUpgrades_eq_of_fork_le upgraded (Nat.le_trans (fork_le_pq _) pqx)
      exact wf.of_advanceSlot holds.registryIndexable booked advancedOk

/-- Every PQ state of a run keeps the attester records well formed, once the end of the
consolidation queue at its last state is below `FAR_FUTURE_EPOCH`: that end never moves back. -/
theorem Run.recordsWellFormed {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (holds : Invariant first.state)
    (wf : first.fork < .pq ∨ ∃ pqf, RecordsWellFormed config first.state pqf)
    (run : Run config checks first last) (pq : .pq ≤ last.fork)
    (booked : last.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠
      FAR_FUTURE_EPOCH) :
    RecordsWellFormed config last.state pq := by
  induction run with
  | nil =>
    rcases wf with early | ⟨_, wf⟩
    · exact absurd pq (Nat.not_le_of_lt early)
    · exact wf
  | @snoc middle _ pre step ih =>
    have middleHolds := Run.invariant holds pre
    refine step.chainStep.recordsWellFormed middleHolds pq ?_ booked
    by_cases mpq : .pq ≤ middle.fork
    · exact .inr ⟨mpq, ih mpq (ne_far_of_le
        (step.chainStep.earliest_le middleHolds mpq pq) booked)⟩
    · exact .inl (Nat.lt_of_not_le mpq)

end EthLib.Consensus