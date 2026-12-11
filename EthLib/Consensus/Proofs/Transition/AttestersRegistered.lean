module

public import EthLib.Consensus.Proofs.Transition.AttesterRecordsEpoch
public import EthLib.Consensus.Proofs.Transition.RegistrationsAppend
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.UpgradeNext
import EthLib.Consensus.Proofs.Transition.UpgradePq
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: every attester is registered

From PQ, every attester record names a registered validator: one that some PQ registration names.

The upgrade seats only registered validators.

Later, only the seat pass of an epoch adds records, and it seats only registered candidates.

Registrations are never removed (`RegistrationsAppend`).
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- From PQ, every attester record names a registered validator. -/
def AttestersRegistered (s : BeaconState preset fork) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ r ∈ (s.attesterRecords pq).data,
    isRegisteredValidator s pq r.validatorIndex = true

namespace AttestersRegistered

/-- Before PQ a state has no attester records. -/
theorem of_lt {s : BeaconState preset fork} (before : fork < .pq) : AttestersRegistered s :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- A step that appends registrations keeps a validator registered. -/
theorem registered_of_append {s t : BeaconState preset fork} (kept : RegistrationsAppend s t)
    (pq : .pq ≤ fork) {index : ValidatorIndex}
    (registered : isRegisteredValidator s pq index = true) :
    isRegisteredValidator t pq index = true := by
  obtain ⟨extra, extended, -⟩ := kept.2 pq
  unfold isRegisteredValidator at registered ⊢
  rw [← Array.any_toList] at registered ⊢
  rw [extended, List.any_append, registered, Bool.true_or]

/-- A step that keeps the records and appends registrations keeps the property. -/
theorem of_records {s t : BeaconState preset fork} (held : AttestersRegistered s)
    (kept : RegistrationsAppend s t) (same : t.attesterRecords = s.attesterRecords) :
    AttestersRegistered t := by
  intro pq r member
  rw [same] at member
  exact registered_of_append kept pq (held pq r member)

end AttestersRegistered

/-! ## The seat pass -/

/-- A seat candidate of a state whose records are registered is registered.

It holds a seat, which needs a record.

Or it is a refill candidate or an eligible entrant, which must be registered. -/
private theorem registered_of_seatCandidate {u : BeaconState preset fork} {pq : .pq ≤ fork}
    (held : ∀ r ∈ records u pq, isRegisteredValidator u pq r.validatorIndex = true)
    {n : ValidatorIndex} (candidate : isSeatCandidate u pq n = true) :
    isRegisteredValidator u pq n = true := by
  unfold isSeatCandidate at candidate
  split at candidate
  · simp at candidate
  simp only [Bool.and_eq_true, Bool.or_eq_true] at candidate
  obtain ⟨-, (seat | refill) | ⟨registered, -⟩⟩ := candidate
  · unfold hasSeat getAttesterRecord? at seat
    split at seat
    · rename_i record _ found _
      have same := Array.find?_some found
      simp only [beq_iff_eq] at same
      rw [← same]
      exact held record (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
    · simp at seat
  · unfold isRefillCandidate at refill
    split at refill
    · simp at refill
    simp only [Bool.and_eq_true] at refill
    exact refill.1.1.1.2
  · exact registered

/-- The moves of the free seats keep each record, and append records of the movers. -/
private theorem moves_mem {pq : .pq ≤ fork} :
    ∀ (l : List ValidatorIndex) (w t : BeaconState preset fork),
      l.foldlM (init := w) (fun state index => do
          let seatBalance ← getSeatEffectiveBalance state index
          return (← moveToAttestingSet config state pq index seatBalance).1) = .ok t →
      ∀ r ∈ records t pq, r ∈ records w pq ∨ r.validatorIndex ∈ l
  | [], w, t, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact fun _ member => .inl member
  | n :: rest, w, t, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, ok⟩ := ok
    obtain ⟨_, -, ⟨m', b⟩, movedOk, last⟩ := step
    simp only [pure, Except.pure, Except.ok.injEq] at last
    subst last
    have appended := (moveToAttestingSet_records movedOk).1
    intro r member
    rcases moves_mem rest _ t ok r member with old | inRest
    · rw [appended, List.mem_append, List.mem_singleton] at old
      rcases old with old | rfl
      · exact .inl old
      · exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ inRest)

/-- A replacement keeps the validator of each record, and appends a record of the entrant. -/
private theorem replace_mem {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {replaced index : ValidatorIndex} {balance : Gwei}
    (ok : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    ∀ r ∈ records t pq,
      (∃ q ∈ records s pq, q.validatorIndex = r.validatorIndex) ∨ r.validatorIndex = index := by
  rw [replaceAttestingValidator_eq] at ok
  obtain ⟨⟨m, b⟩, moved, rest⟩ := bind_ok_iff.mp ok
  have appended := (moveToAttestingSet_records moved).1
  dsimp only at rest
  split at rest
  · split at rest
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      intro r member
      rename_i _ entering _ _ k _
      -- The replacement sets an exit epoch, which keeps the validator of each record.
      have kept : ∀ f : AttesterRecord → AttesterRecord,
          (∀ x, (f x).validatorIndex = x.validatorIndex) →
          ((records m pq).modify k f).map (·.validatorIndex) =
            (records m pq).map (·.validatorIndex) := fun f keeps => by
        refine List.ext_getElem (by simp) fun j _ _ => ?_
        simp only [List.getElem_map, List.getElem_modify]
        split
        · exact keeps _
        · rfl
      have listed : r.validatorIndex ∈ (records m pq).map (·.validatorIndex) := by
        simp only [records, Array.toList_modify] at member kept ⊢
        have mapped := List.mem_map_of_mem (f := fun x : AttesterRecord => x.validatorIndex) member
        rwa [kept (fun record =>
          { record with attesterExitEpoch := entering.attesterActivationEpoch }) fun _ => rfl]
          at mapped
      obtain ⟨q, inM, same⟩ := List.mem_map.mp listed
      rw [appended, List.mem_append, List.mem_singleton] at inM
      rcases inM with old | rfl
      · exact .inl ⟨q, old, same⟩
      · exact .inr same.symm
    · cases rest
  · cases rest

/-- The replacements keep the validator of each record, and append records of the entrants. -/
private theorem replaces_mem {pq : .pq ≤ fork} :
    ∀ (ps : List (ValidatorIndex × ValidatorIndex)) (w t : BeaconState preset fork),
      ps.foldlM (init := w) (fun state (index, replaced) => do
          let seatBalance ← getSeatEffectiveBalance state index
          replaceAttestingValidator config state pq replaced index seatBalance) = .ok t →
      ∀ r ∈ records t pq, (∃ q ∈ records w pq, q.validatorIndex = r.validatorIndex) ∨
        r.validatorIndex ∈ ps.map Prod.fst
  | [], w, t, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact fun r member => .inl ⟨r, member, rfl⟩
  | (n, d) :: rest, w, t, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, ok⟩ := ok
    obtain ⟨_, -, replace⟩ := step
    intro r member
    rcases replaces_mem rest m t ok r member with ⟨q, inM, same⟩ | inRest
    · rcases replace_mem replace q inM with ⟨q', inW, same'⟩ | entrant
      · exact .inl ⟨q', inW, same'.trans same⟩
      · exact .inr (by rw [← same, entrant]; exact List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ inRest)

/-- The seat updates write records only of validators registered where they start.

This holds when the records of that state are registered. -/
theorem processSeatUpdates_registered {pq : .pq ≤ fork} {u t : BeaconState preset fork}
    (held : ∀ r ∈ records u pq, isRegisteredValidator u pq r.validatorIndex = true)
    (ok : processSeatUpdates config u pq = .ok t) :
    ∀ r ∈ records t pq, isRegisteredValidator u pq r.validatorIndex = true := by
  unfold processSeatUpdates at ok
  obtain ⟨churn, -, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact held
  obtain ⟨outside, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, movedOk, ok⟩ := bind_ok_iff.mp ok
  -- A newcomer is a top seat candidate, so it is registered.
  have newcomer : ∀ n ∈ (getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·), isRegisteredValidator u pq n = true :=
    fun n member => registered_of_seatCandidate held
      (isSeatCandidate_of_top (List.mem_filter.mp member).1)
  intro r member
  rcases replaces_mem _ moved t ok r member with ⟨q, inMoved, same⟩ | entrant
  · rw [← same]
    rcases moves_mem _ u moved movedOk q inMoved with old | mover
    · exact held q old
    · exact newcomer _ (List.mem_of_mem_take mover)
  · obtain ⟨p, inZip, same⟩ := List.mem_map.mp entrant
    rw [← same]
    exact newcomer _ (List.mem_of_mem_drop (List.of_mem_zip inZip).1)

/-! ## An epoch, a slot and a block -/

/-- From PQ, each stage of an epoch keeps every attester registered.

Every stage but the seat pass keeps the records.

The seat pass prunes, seats registered candidates, then exits unseated entrants.

The exits keep the records. -/
private theorem attestersRegistered_stage (pq : .pq ≤ fork) {k : EpochStage}
    {s t : BeaconState preset fork} (action : EpochStage.action config checks k s = .ok t)
    (held : AttestersRegistered s) : AttestersRegistered t := by
  have kept := registrationsAppend_stage pq action
  have edge := EpochStage.action_cases.mp action
  by_cases seats : k = .seats
  · subst seats
    simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
    obtain ⟨pruned, seated, prunedOk, seatedOk, exited⟩ := edge
    have sub := (pruneAttesterRecords_records prunedOk).1
    -- The prune writes only the records.
    have same : ∀ i, isRegisteredValidator pruned pq i = isRegisteredValidator s pq i := by
      unfold pruneAttesterRecords at prunedOk
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp prunedOk
      simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact fun _ => rfl
    have seatedHeld := processSeatUpdates_registered (fun r member => by
      rw [same]
      exact held pq r (Array.mem_toList_iff.mp (sub.subset member))) seatedOk
    intro _ r member
    rw [(ActivityStep.of_exitUnseatedEntrants exited).records] at member
    have registered := seatedHeld r (Array.mem_toList_iff.mpr member)
    rw [same] at registered
    exact AttestersRegistered.registered_of_append kept pq registered
  -- Every other stage keeps the records.
  have activity : ActivityStep s t := by
    by_cases deposits : k = .pendingDeposits
    · subst deposits
      have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
      simp only [EpochStage.Edge, electra, processPendingDepositsAtFork, ↓reduceDIte] at edge
      exact processPendingDeposits_of ActivityStep ActivityStep.refl
        (fun one two => one.trans two)
        (fun applied => applyPendingDeposit_of ActivityStep ActivityStep.refl
          (fun one two => one.trans two)
          (fun raised => by
            obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
            exact ⟨rfl, rfl, .of_data rfl⟩)
          (fun added => ActivityStep.of_addValidatorToRegistry added)
          (fun _ _ _ _ => ⟨rfl, rfl, .of_data rfl⟩) applied)
        (fun _ _ _ => ⟨rfl, rfl, .of_data rfl⟩) edge
    by_cases registry : k = .registry
    · subst registry
      simp only [EpochStage.Edge, processRegistryUpdates, pq, ↓reduceIte] at edge
      exact foldlM_ok_rel ActivityStep ActivityStep.refl (fun one two => one.trans two)
        (fun _ _ _ ok => .of_updateRegistryEntryElectra pq ok) edge
    exact edge.activityStep ⟨registry, deposits⟩ seats
  exact held.of_records kept activity.records

/-- From PQ, an epoch keeps every attester registered. -/
theorem attestersRegistered_processEpoch (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (held : AttestersRegistered s) (computed : processEpoch config checks s = .ok t) :
    AttestersRegistered t :=
  (processEpoch_trace computed).transport (fun a b => AttestersRegistered a → AttestersRegistered b)
    (fun _ => id) (fun one two => two ∘ one)
    (fun _ _ _ _ action => attestersRegistered_stage pq action) held

/-- From PQ, a slot keeps every attester registered. -/
theorem attestersRegistered_advanceSlot (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (held : AttestersRegistered s) (computed : advanceSlot config checks s = .ok t) :
    AttestersRegistered t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : AttestersRegistered run.cached := by
    rw [cachedEq]
    exact held
  have epoched : AttestersRegistered run.epoched := by
    rcases epochIfLast_cases run.epochedOk with ⟨-, crossed⟩ | ⟨-, same⟩
    · exact attestersRegistered_processEpoch pq cached crossed
    · rw [same]
      exact cached
  exact epoched

/-- A block keeps every attester registered: it writes no record, and appends registrations. -/
theorem attestersRegistered_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (held : AttestersRegistered s) (computed : processBlock config checks engine s block = .ok t) :
    AttestersRegistered t :=
  held.of_records (registrationsAppend_processBlock computed)
    (attesterRecords_processBlock computed)

/-! ## The upgrade and a run -/

/-- The upgrade to PQ copies the registrations of the merged Heze state. -/
private theorem upgradeToPq_validatorPqRegistrations {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations pre = .ok merged) :
    post.validatorPqRegistrations (by decide) = merged.validatorPqRegistrations (by decide) := by
  obtain ⟨m, mid, mok, upgraded, restarted⟩ := upgradeToPq_merged ok
  rw [merge] at mok
  cases mok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  unfold upgradeToPqMerged at upgraded
  rw [bind_ok_iff] at upgraded
  obtain ⟨validators, -, upgraded⟩ := upgraded
  dsimp only at upgraded
  split at upgraded
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at upgraded
    obtain ⟨_, -, _, -, _, -, rfl⟩ := upgraded
    rfl
  · simp only [bind_ok_iff] at upgraded
    obtain ⟨_, -, _, committees, -⟩ := upgraded
    simp [liftSsz, Except.mapError] at committees

/-- The upgrade to PQ seats only registered validators. -/
theorem attestersRegistered_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    AttestersRegistered post := by
  intro pq r member
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨-, -, each⟩ := computeAttesterRecords_spec (upgradeToPq_attesterRecords ok merge)
  obtain ⟨-, -, registered, -⟩ := each r member
  obtain ⟨q, listed, named⟩ :=
    mem_pqRegisteredIndices (Std.TreeSet.contains_iff_mem.mpr registered)
  unfold isRegisteredValidator
  rw [upgradeToPq_validatorPqRegistrations ok merge, ← Array.any_toList, List.any_eq_true]
  refine ⟨q, Array.mem_toList_iff.mpr listed, ?_⟩
  rw [UInt64.toNat_inj.mp named]
  exact beq_self_eq_true _

/-- An upgrade keeps every attester registered: only the upgrade to PQ writes records. -/
theorem attestersRegistered_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    AttestersRegistered post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact attestersRegistered_upgradeToPq upgraded
  case pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    first
      | (obtain ⟨_, -, rfl⟩ := computed; exact fun pq => absurd pq (by dsimp only; decide))
      | cases computed

/-- Every attester of every state of a run from genesis is registered, with no premise. -/
theorem Run.attestersRegistered {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    AttestersRegistered x.state := by
  induction run with
  | nil => exact .of_lt (Nat.lt_of_lt_of_le genesis.before (by decide))
  | @snoc middle _ _ step held =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
      refine processUpgrades_induction (forked := ⟨_, advanced⟩)
        (property := fun z => AttestersRegistered z.state)
        (fun _ upgraded => attestersRegistered_upgradeNext upgraded) ?_ upgrades
      by_cases pq : .pq ≤ middle.fork
      · exact attestersRegistered_advanceSlot pq held slot
      · exact .of_lt (Nat.lt_of_not_le pq)
    | block _ _ _ applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      exact attestersRegistered_processBlock held blockRun.processedOk

end EthLib.Consensus
