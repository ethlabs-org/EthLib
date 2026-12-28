module

public import EthLib.Consensus.Transition.IzarConsolidations

/-!
# The order and the eligibility of the consolidations at the Izar upgrade

The pending consolidations come before the consolidations by PQ registration (`consolidationPairs_ok`).

The consolidations by PQ registration keep registration order: they are a filter of the records, with no sorting (`pqConsolidationPairsOf_ok`).

The exit guard applies only to them; a pending consolidation is collected whatever its source's exit epoch.

`isValidConsolidation_eq_true_iff` states the checks of `is_valid_consolidation`.

The controls at the end run `processConsolidationsWith` on small cases.

The source is izar/fork.md.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- A consolidation is valid exactly when two conditions hold.

The source is activated and not slashed.

The target has not initiated an exit and is not a legacy validator. -/
theorem isValidConsolidation_eq_true_iff {currentEpoch : Epoch} {source target : ConsolidationParty} :
    isValidConsolidation currentEpoch source target = true ↔
      source.activationEpoch ≤ currentEpoch ∧ source.slashed = false ∧
        target.exitEpoch = FAR_FUTURE_EPOCH ∧ target.legacy = false := by
  unfold isValidConsolidation
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_iff_eq, UInt64.not_lt, and_assoc]

/-- Whether a record is a consolidation by PQ registration, given the exit epochs before the upgrade. -/
abbrev IsPqConsolidation (finalizedSlot : Nat) (exitEpoch : ValidatorIndex → Epoch)
    (r : ValidatorPQRegistration) : Prop :=
  r.slot.toNat ≤ finalizedSlot ∧ r.validatorIndex ≠ r.targetIndex ∧
    exitEpoch r.validatorIndex = FAR_FUTURE_EPOCH

/-- Assume every exit epoch can be read.

Then the consolidations by PQ registration are the records that qualify.

They come in registration order, with no sorting. -/
theorem pqConsolidationPairsOf_ok (regs : List ValidatorPQRegistration) (finalizedSlot : Nat)
    (exitEpoch : ValidatorIndex → Epoch) :
    pqConsolidationPairsOf regs finalizedSlot (fun i => .ok (exitEpoch i)) =
      .ok ((regs.filter fun r => decide (IsPqConsolidation finalizedSlot exitEpoch r)).map
        fun r => (r.validatorIndex, r.targetIndex)) := by
  -- Each step reads its exit epoch without failing.
  have step : ∀ r : ValidatorPQRegistration,
      (if r.slot.toNat ≤ finalizedSlot ∧ r.validatorIndex ≠ r.targetIndex then do
          let exit ← (Except.ok (exitEpoch r.validatorIndex) : Except AccessorError Epoch)
          return if exit = FAR_FUTURE_EPOCH then some (r.validatorIndex, r.targetIndex) else none
        else return none) =
        Except.ok (if IsPqConsolidation finalizedSlot exitEpoch r then
          some (r.validatorIndex, r.targetIndex) else none) := by
    intro r
    unfold IsPqConsolidation
    by_cases hc : r.slot.toNat ≤ finalizedSlot ∧ r.validatorIndex ≠ r.targetIndex
    · by_cases he : exitEpoch r.validatorIndex = FAR_FUTURE_EPOCH
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2, he⟩]
        show Except.ok (if exitEpoch r.validatorIndex = FAR_FUTURE_EPOCH then _ else _) = _
        rw [ite_eq_left he]
      · rw [ite_eq_left hc, ite_eq_right (fun h => he h.2.2)]
        show Except.ok (if exitEpoch r.validatorIndex = FAR_FUTURE_EPOCH then _ else _) = _
        rw [ite_eq_right he]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
      rfl
  unfold pqConsolidationPairsOf
  induction regs with
  | nil => rfl
  | cons r regs ih =>
    rw [List.filterMapM_cons, step r, List.filter_cons]
    by_cases hq : IsPqConsolidation finalizedSlot exitEpoch r
    · rw [ite_eq_left hq, decide_eq_true hq, ite_eq_left rfl]
      rw [ih]
      rfl
    · rw [ite_eq_right hq, decide_eq_false hq]
      exact ih

/-- The consolidations that `process_consolidations` considers are the pending ones, in queue order.

Those by PQ registration follow them. -/
theorem consolidationPairs_ok {preset : Preset} {pre : BeaconState preset .hegota}
    {pq : List (ValidatorIndex × ValidatorIndex)} (ok : pqConsolidationPairs pre = .ok pq) :
    consolidationPairs pre = .ok (pendingConsolidationPairs pre ++ pq) := by
  unfold consolidationPairs
  rw [ok]
  rfl

/-- A pending consolidation is collected whatever the exit epoch of its source.

The exit guard is only for consolidations by PQ registration. -/
theorem mem_consolidationPairs_of_pending {preset : Preset} {pre : BeaconState preset .hegota}
    {pq : List (ValidatorIndex × ValidatorIndex)} (ok : pqConsolidationPairs pre = .ok pq)
    {p : PendingConsolidation} (mem : p ∈ (pre.pendingConsolidations (by decide)).data) :
    ∃ l, consolidationPairs pre = .ok l ∧ (p.sourceIndex, p.targetIndex) ∈ l := by
  refine ⟨_, consolidationPairs_ok ok, List.mem_append_left _ ?_⟩
  exact List.mem_map.mpr ⟨p, Array.mem_toList_iff.mpr mem, rfl⟩

/-- `processConsolidationsWith` checks and applies the pairs one after another, in list order. -/
theorem processConsolidationsWith_append {σ ε : Type} (l l' : List (ValidatorIndex × ValidatorIndex))
    (currentEpoch : Epoch) (party : σ → ValidatorIndex → Except ε ConsolidationParty)
    (apply : σ → ValidatorIndex → ValidatorIndex → Except ε σ) (post : σ) :
    processConsolidationsWith (l ++ l') currentEpoch party apply post =
      (processConsolidationsWith l currentEpoch party apply post >>=
        processConsolidationsWith l' currentEpoch party apply) := by
  unfold processConsolidationsWith
  rw [List.foldlM_append]

/-- Setting a balance keeps everything but the balances. -/
theorem setBalance_eq_ok {fork : Fork} {preset : Preset} {state after : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei} (set : state.setBalance index balance = .ok after) :
    ∃ inside, after = state.putBalance index.toNat inside balance := by
  unfold BeaconState.setBalance at set
  split at set
  · next inside => exact ⟨inside, (Except.ok.inj set).symm⟩
  · cases set

/-- `apply_consolidation` changes only balances: the validators of the upgraded state stay.

So the effective balances wait for the final pass of the upgrade.

For the same reason, the parties that `processConsolidationsWith` reads do not change. -/
theorem applyConsolidation_validators {fork : Fork} {preset : Preset}
    {pre : BeaconState preset .hegota}
    {maxEffective : BeaconState preset fork → ValidatorIndex → Except AccessorError Gwei}
    {post after : BeaconState preset fork} {source target : ValidatorIndex}
    (ok : applyConsolidation pre maxEffective post source target = .ok after) :
    after.validators = post.validators := by
  simp only [applyConsolidation, increaseBalance, decreaseBalance, bind, Except.bind] at ok
  repeat' split at ok
  all_goals first
    | cases ok
    | (obtain ⟨_, rfl⟩ := setBalance_eq_ok ok
       clear ok
       simp only at *
       obtain ⟨_, rfl⟩ := setBalance_eq_ok ‹BeaconState.setBalance _ _ _ = Except.ok _›
       rfl)

/-! ## Controls -/

namespace IzarConsolidationControls

/-- A record of `validatorIndex` for `targetIndex`, written at `slot`. -/
def record (validatorIndex targetIndex : ValidatorIndex) (slot : Slot) : ValidatorPQRegistration :=
  { validatorIndex, pqData := Vector.replicate 80 0, targetIndex, sweepThreshold := 0, slot }

/-- Validator 3 has initiated an exit; the others have not. -/
def exits (i : ValidatorIndex) : Epoch := if i = 3 then 10 else FAR_FUTURE_EPOCH

/-- Registration order, not slot order: the later record 5 → 1 comes before 4 → 2.

Record 6 → 6 is a self-registration, 7 → 1 is written after the finalized slot 32, and 3 → 1 has an exited source. -/
def regs : List ValidatorPQRegistration :=
  [record 5 1 30, record 4 2 8, record 6 6 0, record 7 1 33, record 3 1 0]

/-- Only 5 → 1 and 4 → 2 qualify, kept in registration order. -/
theorem pq_pairs : pqConsolidationPairsOf regs 32 (fun i => .ok (exits i)) = .ok [(5, 1), (4, 2)] := by
  rw [pqConsolidationPairsOf_ok]
  rfl

/-- The record written at the finalized slot itself qualifies. -/
theorem pq_pairs_at_finalized :
    pqConsolidationPairsOf [record 5 1 32] 32 (fun i => .ok (exits i)) = .ok [(5, 1)] := by
  rw [pqConsolidationPairsOf_ok]
  rfl

/-- A missing source is an error, as `pre.validators[i]` fails in the specification. -/
theorem pq_pairs_missing :
    pqConsolidationPairsOf [record 9 1 0] 32
      (fun i => if i = 9 then .error (.indexOutOfRange 9) else .ok FAR_FUTURE_EPOCH) =
      .error (.indexOutOfRange 9) := rfl

/-- A record that does not qualify does not read its source. -/
theorem pq_pairs_lazy :
    pqConsolidationPairsOf [record 9 1 33, record 9 9 0] 32
      (fun i => if i = 9 then .error (.indexOutOfRange 9) else .ok FAR_FUTURE_EPOCH) = .ok [] := rfl

/-- In the controls, validator 3 of the upgraded state has exited, and 6 is slashed.

Validator 8 has not been activated by epoch 100.

Validator 2 is a legacy target, and 1 is a PQ target. -/
def parties (i : ValidatorIndex) : Except String ConsolidationParty :=
  if i = 9 then .error "missing"
  else .ok {
    activationEpoch := (if i = 8 then 101 else 0)
    slashed := decide (i = 6)
    exitEpoch := (if i = 3 then 10 else FAR_FUTURE_EPOCH)
    legacy := decide (i = 2) }

/-- The controls record the pairs that they apply. -/
def run (pairs : List (ValidatorIndex × ValidatorIndex)) :
    Except String (List (ValidatorIndex × ValidatorIndex)) :=
  processConsolidationsWith pairs 100 (fun _ => parties) (fun post s t => .ok (post ++ [(s, t)])) []

/-- The pending consolidations are applied before those by PQ registration. -/
theorem pending_first :
    run ([(3, 1)] ++ [(5, 1)]) = .ok [(3, 1), (5, 1)] := rfl

/-- A pending consolidation from an exited source is still applied.

The exit guard is only for consolidations by PQ registration. -/
theorem pending_exited_source : run [(3, 1)] = .ok [(3, 1)] := rfl

/-- A slashed source and a source activated after the current epoch are skipped.

An exited target and a legacy target are skipped too. -/
theorem invalid_skipped :
    run [(6, 1), (8, 1), (5, 3), (5, 2), (4, 1)] = .ok [(4, 1)] := rfl

/-- A source activated at the current epoch is valid. -/
theorem activation_at_epoch :
    processConsolidationsWith [(8, 1)] 101 (fun _ => parties)
      (fun post s t => .ok (post ++ [(s, t)])) [] = .ok [(8, 1)] := rfl

/-- A missing party is an error, even for a pair that would be skipped. -/
theorem missing_party : run [(6, 9)] = .error "missing" := rfl

end IzarConsolidationControls

end EthLib.Consensus
