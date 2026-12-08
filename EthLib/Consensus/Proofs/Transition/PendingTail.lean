module

public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: registry entries past a boundary stay pending through slots and blocks

Each entry from a position on is pending at an epoch, or from PQ activates late after it.

Take the epoch at or before the current one.

A block keeps that property, and an epoch keeps it when its finalized epoch is at most the epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- A registry entry past the boundary, at an epoch.

It is pending: it becomes eligible only after the epoch, and has no activation epoch yet.

From PQ it may instead activate late: at least `MAX_SEED_LOOKAHEAD + 1` epochs after the epoch. -/
def TailEntry (preset : Preset) (fork : Fork) (epoch : Epoch) (validator : Validator) : Prop :=
  (epoch < validator.activationEligibilityEpoch ∧
      validator.activationEpoch = FAR_FUTURE_EPOCH) ∨
    (.pq ≤ fork ∧
      epoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ validator.activationEpoch.toNat)

/-- Each registry entry from the position on is an entry past the boundary at the epoch. -/
def PendingTail (count : Nat) (epoch : Epoch) (state : BeaconState preset fork) : Prop :=
  ∀ index validator, count ≤ index → state.validators.data[index]? = some validator →
    TailEntry preset fork epoch validator

/-- An entry with the same activation fields is past the boundary when the old one is. -/
private theorem TailEntry.of_eq {epoch : Epoch} {old validator : Validator}
    (eligibility : validator.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (activation : validator.activationEpoch = old.activationEpoch)
    (entry : TailEntry preset fork epoch old) : TailEntry preset fork epoch validator := by
  unfold TailEntry at *
  rw [eligibility, activation]
  exact entry

/-- An entry that keeps its activation and becomes eligible after the epoch stays in the tail. -/
private theorem TailEntry.of_eligible {epoch : Epoch} {old validator : Validator}
    (eligible : epoch < validator.activationEligibilityEpoch)
    (activation : validator.activationEpoch = old.activationEpoch)
    (entry : TailEntry preset fork epoch old) : TailEntry preset fork epoch validator := by
  rcases entry with ⟨_, pending⟩ | late
  · exact Or.inl ⟨eligible, activation.trans pending⟩
  · exact Or.inr (activation ▸ late)

/-- Before PQ an entry past the boundary is pending. -/
private theorem TailEntry.pending {epoch : Epoch} {validator : Validator} (before : fork < .pq)
    (entry : TailEntry preset fork epoch validator) :
    epoch < validator.activationEligibilityEpoch ∧
      validator.activationEpoch = FAR_FUTURE_EPOCH :=
  entry.resolve_right fun late => absurd late.1 (Nat.not_le_of_lt before)

/-- Equal registries preserve the pending suffix without any slot condition. -/
private theorem pendingTail_of_validators {state after : BeaconState preset fork}
    {count : Nat} {epoch : Epoch} (same : after.validators.data = state.validators.data)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  intro index validator lower found
  exact tail index validator lower (same ▸ found)

/-- Replacing an entry preserves the suffix if it preserves the entry's pending condition. -/
private theorem pendingTail_setValidatorAt_of {state after : BeaconState preset fork}
    {position count : Nat} {epoch : Epoch} {old validator : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position validator = .ok after)
    (kept : TailEntry preset fork epoch old → TailEntry preset fork epoch validator)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  intro index entry lower read
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at read
  split at read
  · rename_i same
    subst index
    cases read
    exact kept (tail position old lower (by rw [Array.getElem?_eq_getElem inside, oldEq]))
  · exact tail index entry lower read

/-- Replacing an entry with unchanged activation fields preserves the suffix. -/
private theorem pendingTail_setValidatorAt {state after : BeaconState preset fork}
    {position count : Nat} {epoch : Epoch} {old validator : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position validator = .ok after)
    (eligibility : validator.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (activation : validator.activationEpoch = old.activationEpoch)
    (tail : PendingTail count epoch state) : PendingTail count epoch after :=
  pendingTail_setValidatorAt_of found set (TailEntry.of_eq eligibility activation) tail

/-- Effective-balance updates cannot change pending activation eligibility or activation. -/
private theorem pendingTail_processEffectiveBalanceUpdates {state after : BeaconState preset fork}
    {count : Nat} {epoch : Epoch}
    (run : processEffectiveBalanceUpdates state = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  apply processEffectiveBalanceUpdates_induction (PendingTail count epoch)
    (fun s i t before ok => ?_) tail run
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  exact pendingTail_setValidatorAt found set rfl rfl before

/-- Scheduling an exit preserves both activation fields of the pending suffix. -/
private theorem pendingTail_initiateValidatorExit {config : Config}
    {state after : BeaconState preset fork} {index : ValidatorIndex}
    {count : Nat} {epoch : Epoch}
    (run : initiateValidatorExit config state index = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  obtain ⟨validator, found, unchanged | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok run
  · rw [unchanged.2]; exact tail
  · have same := (exitQueue_validators_removed queue).1
    rw [setValidator_eq_setValidatorAt] at set
    have queuedFound : getValidatorAt queued index.toNat = .ok validator := by
      rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]
      exact found
    exact pendingTail_setValidatorAt queuedFound set rfl rfl
      (pendingTail_of_validators (congrArg (·.data) same) tail)

/-- Slashing changes exit, withdrawal and slashed fields, but not pending activation fields. -/
private theorem pendingTail_slashValidator {config : Config}
    {state after : BeaconState preset fork} {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex} {count : Nat} {epoch : Epoch}
    (run : slashValidator config state index whistleblower = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  obtain ⟨run, done⟩ := slashValidator_ok run
  have kept : after.validators = run.last.validators := by rw [done, run.validators_result]
  have same := kept.trans ((increaseBalance_validators run.lastOk).trans
      ((increaseBalance_validators run.raisedOk).trans (decreaseBalance_validators run.loweredOk)))
  have set := run.markedOk
  have found := run.validatorOk
  rw [setValidator_eq_setValidatorAt] at set
  rw [getValidator_eq_getValidatorAt] at found
  exact pendingTail_of_validators (congrArg (·.data) same)
    (pendingTail_setValidatorAt found set rfl rfl
      (pendingTail_initiateValidatorExit run.exitedOk tail))

/-- A proposer slashing preserves the pending activation suffix. -/
private theorem pendingTail_processProposerSlashing {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : ProposerSlashing fork}
    {count : Nat} {epoch : Epoch}
    (run : processProposerSlashing config checks state slashing = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  have slashed := slashValidator_of_processProposerSlashing run
  exact pendingTail_slashValidator slashed tail

/-- An attester-slashing step either keeps the state or slashes its selected validator. -/
private theorem pendingTail_slashIfSlashable {config : Config}
    {step next : BeaconState preset fork × Bool} {index : ValidatorIndex}
    {count : Nat} {epoch : Epoch}
    (run : slashIfSlashable config step index = .ok next)
    (tail : PendingTail count epoch step.1) : PendingTail count epoch next.1 := by
  obtain ⟨state, flag⟩ := step
  obtain ⟨steps, rfl⟩ := slashIfSlashable_steps run
  exact steps.result_of flag tail fun _ _ slashed => pendingTail_slashValidator slashed tail

/-- The existing attester-slashing fold preserves the pending activation suffix. -/
private theorem pendingTail_processAttesterSlashing {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    {count : Nat} {epoch : Epoch}
    (run : processAttesterSlashing config checks state slashing = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing run
  exact foldlM_ok_invariant (fun step => PendingTail count epoch step.1)
    (fun _ _ _ before ok => pendingTail_slashIfSlashable ok before) tail folded

/-- Electra registry updates cannot activate entries beyond the finalized boundary. -/
private theorem pendingTail_updateRegistryEntryElectra {config : Config}
    {state after : BeaconState preset fork} {index count : Nat} {epoch activation : Epoch}
    (run : updateRegistryEntryElectra config activation state index = .ok after)
    (boundary : epoch ≤ getCurrentEpoch state)
    (finalized : state.finalizedCheckpoint.epoch ≤ epoch) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at run
  obtain ⟨old, found, rest⟩ := run
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at rest
    obtain ⟨next, nextOk, set⟩ := rest
    have sum := (addChecked_ok_iff.mp nextOk).2
    have bound := UInt64.le_iff_toNat_le.mp boundary
    simp only [UInt64.toNat_one] at sum
    have later : epoch < next := UInt64.lt_iff_toNat_lt.mpr (by omega)
    exact pendingTail_setValidatorAt_of found set (TailEntry.of_eligible later rfl) tail
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨_, _, exited⟩ := rest
    exact pendingTail_initiateValidatorExit exited tail
  split at rest
  · rename_i eligible
    simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at eligible
    apply pendingTail_setValidatorAt_of found (liftAccessor_ok.mp rest) (fun entry => ?_) tail
    have beyond := (entry.pending eligible.1).1
    exact False.elim (UInt64.not_lt.mpr (UInt64.le_trans eligible.2.1 finalized) beyond)
  · cases rest; exact tail

/-- The churn books an activation at least `MAX_SEED_LOOKAHEAD + 1` epochs late.

It is late after the current epoch, so after every epoch up to it. -/
private theorem late_of_moveToActiveValidator {perEpoch amount forkEpoch booked : UInt64}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {s t : BeaconState preset fork}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, booked))
    (boundary : epoch ≤ getCurrentEpoch s) :
    epoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ booked.toNat ∧ t.slot = s.slot := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨placedEpoch, left⟩, queued, _, _, _, set, written, bookedEq⟩ := moved
  subst bookedEq
  subst written
  obtain ⟨_, rfl⟩ := setValidator_ok set
  have firstEq := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have placed := UInt64.le_iff_toNat_le.mp (churnQueue_spend queued).1
  have upper : first.toNat ≤ (max (s.earliestConsolidationEpoch electra) first).toNat := by
    rw [UInt64.max_def]
    split
    · exact Nat.le_refl _
    · rename_i lower
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp lower))
  have bound := UInt64.le_iff_toNat_le.mp boundary
  refine ⟨?_, rfl⟩
  dsimp only
  omega

/-- From PQ, moving one validator to active keeps the tail: the moved entry activates late. -/
private theorem pendingTail_moveToActiveValidator (pq : .pq ≤ fork)
    {perEpoch amount forkEpoch booked : UInt64} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {s t : BeaconState preset fork} {count : Nat} {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, booked))
    (boundary : epoch ≤ getCurrentEpoch s) (tail : PendingTail count epoch s) :
    PendingTail count epoch t ∧ t.slot = s.slot ∧
      epoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ booked.toNat := by
  obtain ⟨_, entered, _, final, activation, -⟩ := PqDeposits.moveToActiveValidator_entry moved
  obtain ⟨late, slot⟩ := late_of_moveToActiveValidator moved boundary
  refine ⟨fun position validator lower found => ?_, slot, late⟩
  by_cases hit : position = index.toNat
  · subst hit
    rw [getValidator_eq_ok_iff.mp final] at found
    cases found
    exact Or.inr ⟨pq, activation ▸ late⟩
  · rw [(PqDeposits.moveToActiveValidator_other hit moved).1] at found
    exact tail position validator lower found

/-- From PQ, the refill moves validators to active, each with a late activation. -/
private theorem pendingTail_refill {config : Config} {churn : Gwei} {electra : .pectra ≤ fork}
    (pq : .pq ≤ fork) {state after : BeaconState preset fork} {count : Nat} {epoch : Epoch}
    (filled : PqDeposits.refill config churn state electra = .ok after)
    (boundary : epoch ≤ getCurrentEpoch state) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  unfold PqDeposits.refill at filled
  split at filled
  · cases filled; exact tail
  have kept := foldlM_ok_invariant
    (fun s : BeaconState preset fork => PendingTail count epoch s ∧ s.slot = state.slot)
    (fun s _ next held step => by
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨_, _, ⟨_, _⟩, moved, rfl⟩ := step
      obtain ⟨movedTail, slot, -⟩ := pendingTail_moveToActiveValidator pq moved
        (by simpa only [getCurrentEpoch, held.2] using boundary) held.1
      exact ⟨movedTail, slot.trans held.2⟩)
    ⟨tail, rfl⟩ filled
  exact kept.1

/-- From PQ, the registry pass and the refill keep a tail beyond the finalized boundary. -/
private theorem pendingTail_processRegistryUpdatesPq {config : Config} (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {count : Nat} {epoch : Epoch}
    (run : processRegistryUpdates config state = .ok after)
    (boundary : epoch ≤ getCurrentEpoch state)
    (finalized : state.finalizedCheckpoint.epoch ≤ epoch) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq run
  have passed := foldlM_ok_invariant
    (fun s => PendingTail count epoch s ∧ s.slot = state.slot ∧
      s.finalizedCheckpoint = state.finalizedCheckpoint)
    (fun _ _ _ before ok => by
      have frame := frame_updateRegistryEntryElectra ok
      refine ⟨pendingTail_updateRegistryEntryElectra ok ?_ ?_ before.1,
        frame.slot.trans before.2.1, frame.finalized.trans before.2.2⟩
      · simpa only [getCurrentEpoch, before.2.1] using boundary
      · simpa only [before.2.2] using finalized)
    ⟨tail, rfl, rfl⟩ pass
  exact pendingTail_refill pq refill (by simpa only [getCurrentEpoch, passed.2.1] using boundary)
    passed.1

/-- The actual Electra registry fold preserves a tail beyond the finalized boundary. -/
private theorem pendingTail_processRegistryUpdatesElectra {config : Config}
    {state after : BeaconState preset fork} {count : Nat} {epoch : Epoch}
    (electra : .pectra ≤ fork) (run : processRegistryUpdates config state = .ok after)
    (boundary : epoch ≤ getCurrentEpoch state)
    (finalized : state.finalizedCheckpoint.epoch ≤ epoch) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  by_cases pq : .pq ≤ fork
  · exact pendingTail_processRegistryUpdatesPq pq run boundary finalized tail
  have result := processRegistryUpdates_invariant_of_electra electra (Nat.lt_of_not_le pq)
    (fun s => PendingTail count epoch s ∧ s.slot = state.slot ∧
      s.finalizedCheckpoint = state.finalizedCheckpoint)
    (fun _ _ s i t before ok => by
      have frame := frame_updateRegistryEntryElectra ok
      refine ⟨pendingTail_updateRegistryEntryElectra ok ?_ ?_ before.1,
        frame.slot.trans before.2.1, frame.finalized.trans before.2.2⟩
      · simpa only [getCurrentEpoch, before.2.1] using boundary
      · simpa only [before.2.2] using finalized)
    ⟨tail, rfl, rfl⟩ run
  exact result.1

/-- The legacy first pass queues eligibility after the boundary and keeps activation unassigned. -/
private theorem pendingTail_updateRegistryEntry {config : Config}
    {state after : BeaconState preset fork} {index count : Nat} {epoch : Epoch}
    (run : updateRegistryEntry config state index = .ok after)
    (boundary : epoch ≤ getCurrentEpoch state) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at run
  obtain ⟨old, found, queued, queue, marked, set, rest⟩ := run
  have markedTail : PendingTail count epoch marked := by
    apply pendingTail_setValidatorAt_of found set (fun entry => ?_) tail
    unfold queueForActivation at queue
    split at queue
    · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
        pure, Except.pure, Except.ok.injEq] at queue
      obtain ⟨next, nextOk, rfl⟩ := queue
      have sum := (addChecked_ok_iff.mp nextOk).2
      have bound := UInt64.le_iff_toNat_le.mp boundary
      simp only [UInt64.toNat_one] at sum
      have later : epoch < next := UInt64.lt_iff_toNat_lt.mpr (by omega)
      exact TailEntry.of_eligible (old := old) later rfl entry
    · cases queue; exact entry
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨_, _, exited⟩ := rest
    exact pendingTail_initiateValidatorExit exited markedTail
  · cases rest; exact markedTail

/-- Both registry schedules keep the pending suffix beyond their finalized boundary. -/
private theorem pendingTail_processRegistryUpdates {config : Config}
    {state after : BeaconState preset fork} {count : Nat} {epoch : Epoch}
    (run : processRegistryUpdates config state = .ok after)
    (boundary : epoch ≤ getCurrentEpoch state)
    -- The activation queue admits only entries that were eligible by the finalized epoch.
    (finalized : state.finalizedCheckpoint.epoch ≤ epoch) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  by_cases electra : .pectra ≤ fork
  · exact pendingTail_processRegistryUpdatesElectra electra run boundary finalized tail
  obtain ⟨updated, _, first, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) run
  have updatedFacts := foldlM_ok_invariant
    (fun s => PendingTail count epoch s ∧ s.slot = state.slot ∧
      s.finalizedCheckpoint = state.finalizedCheckpoint)
    (fun s i t before ok => by
      have frame := frame_updateRegistryEntry ok
      refine ⟨pendingTail_updateRegistryEntry ok ?_ before.1,
        frame.slot.trans before.2.1, frame.finalized.trans before.2.2⟩
      simpa only [getCurrentEpoch, before.2.1] using boundary)
    ⟨tail, rfl, rfl⟩ first
  have queueBefore : ∀ index ∈ activationQueue updated, index.toNat < count := by
    intro index member
    obtain ⟨position, validator, equal, found, eligible⟩ := mem_activationQueue member
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have small := updated.validators.bound
      (Nat.lt_trans (Nat.lt_of_not_le electra) (by decide : Fork.pectra < .glamsterdam))
    have exactIndex : index.toNat = position := by
      rw [← equal, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
        have := UInt64.toNat_lt preset.VALIDATOR_REGISTRY_LIMIT
        change position < 18446744073709551616
        omega)]
    rw [exactIndex]
    by_contra outside
    have beyond := ((updatedFacts.1 position validator (Nat.le_of_not_gt outside) found).pending
      (Nat.lt_trans (Nat.lt_of_not_le electra) (by decide))).1
    have lower : validator.activationEligibilityEpoch ≤ updated.finalizedCheckpoint.epoch := by
      simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at eligible
      exact eligible.1
    rw [updatedFacts.2.2] at lower
    exact UInt64.not_lt.mpr (UInt64.le_trans lower finalized) beyond
  apply foldlM_ok_invariant_of_mem (PendingTail count epoch) (fun s index t member before ok => ?_)
    updatedFacts.1 activated
  have lower : index.toNat < count := queueBefore index (List.mem_of_mem_take member)
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, set⟩ := ok
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  intro position validator beyond found
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at found
  split at found
  · omega
  · exact before position validator beyond found

/-- A newly deposited validator is pending beyond every finite boundary epoch. -/
private theorem pendingTail_addValidator {state after : BeaconState preset fork}
    {count : Nat} {epoch : Epoch} {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (run : addValidatorToRegistry state pubkey credentials amount = .ok after)
    (finite : epoch < FAR_FUTURE_EPOCH) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  have added := addValidatorToRegistry_validators_eq_push run
  intro index validator lower found
  rw [added, Array.getElem?_push] at found
  split at found
  · cases found
    exact Or.inl ⟨finite, rfl⟩
  · exact tail index validator lower found

/-- A pending deposit cannot assign either activation epoch. -/
private theorem pendingTail_applyPendingDeposit {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    {count : Nat} {epoch : Epoch}
    (run : applyPendingDeposit config checks state deposit = .ok after)
    (finite : epoch < FAR_FUTURE_EPOCH) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  rcases applyPendingDeposit_cases run with rfl | ⟨_, run⟩ | ⟨_, run⟩
  · exact tail
  · exact pendingTail_of_validators (congrArg (·.data) (increaseBalance_validators run)) tail
  · exact pendingTail_addValidator run finite tail

/-- Both deposit rules preserve pending activation fields, including a newly appended entry. -/
private theorem pendingTail_applyDeposit {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} {signature : Cryptography.Bls.BLSSignature}
    {count : Nat} {epoch : Epoch}
    (run : applyDeposit config checks state pubkey credentials amount signature = .ok after)
    (finite : epoch < FAR_FUTURE_EPOCH) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  rcases applyDeposit_cases run with rfl | ⟨_, middle, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, applied⟩
  · exact tail
  · exact pendingTail_of_validators rfl tail
  · exact pendingTail_of_validators (state := middle) rfl
      (pendingTail_addValidator added finite tail)
  · exact pendingTail_applyPendingDeposit applied finite tail

/-- Checking a block deposit and advancing its deposit index do not change the pending suffix. -/
private theorem pendingTail_processDeposit {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {before : fork < .hegota} {deposit : Deposit}
    {count : Nat} {epoch : Epoch}
    (run : processDeposit config checks before state deposit = .ok after)
    (finite : epoch < FAR_FUTURE_EPOCH) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  obtain ⟨_, _, _, _, applied⟩ := processDeposit_ok run
  exact pendingTail_applyDeposit applied finite (pendingTail_of_validators rfl tail)

/-- A checked voluntary exit preserves the pending activation fields. -/
private theorem pendingTail_processVoluntaryExit {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {signed : SignedVoluntaryExit}
    {count : Nat} {epoch : Epoch}
    (run : processVoluntaryExit config checks state signed = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after :=
  pendingTail_initiateValidatorExit (processVoluntaryExit_initiates run) tail

/-- A credential change leaves both activation fields unchanged. -/
private theorem pendingTail_processBlsToExecutionChange {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange} {count : Nat} {epoch : Epoch}
    (run : processBlsToExecutionChange config checks state signed = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  obtain ⟨changeRun, rfl⟩ := processBlsToExecutionChange_ok run
  have found := changeRun.validatorOk
  have set := changeRun.nextOk
  rw [setValidator_eq_setValidatorAt] at set
  have read :
      getValidatorAt state signed.message.validatorIndex.toNat = .ok changeRun.validator := by
    rwa [← getValidator_eq_getValidatorAt]
  exact pendingTail_setValidatorAt read set rfl rfl tail

/-- From PQ, a reserve exit writes only the exit and withdrawable epochs. -/
private theorem pendingTail_initiateReserveExit {forkEpoch : Epoch}
    {state after : BeaconState preset fork} {index : ValidatorIndex} {count : Nat} {epoch : Epoch}
    (run : PqDeposits.initiateReserveExit forkEpoch state index = .ok (after, true))
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  obtain ⟨_, _, found, _, set⟩ := PqDeposits.initiateReserveExit_success run
  rw [setValidator_eq_setValidatorAt] at set
  rw [getValidator_eq_getValidatorAt] at found
  exact pendingTail_setValidatorAt found set rfl rfl tail

/-- A withdrawal request keeps the state, exits a reserve validator, or runs an accepted request.

The reserve exit happens only from PQ. -/
private theorem withdrawalRequest_cases_atFork {config : Config} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    t = s ∨ (.pq ≤ fork ∧
        ∃ i, PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s i = .ok (t, true)) ∨
      (∃ index validator, WithdrawalAccepted config s request index validator ∧
        initiateValidatorExit config s index = .ok t) ∨
      ∃ index validator owed, WithdrawalAccepted config s request index validator ∧
        requestPartialWithdrawal config s electra index validator request.amount owed = .ok t := by
  have accepted {position : Fin s.validators.data.size} {index : ValidatorIndex}
      (located : findValidatorByPubkey s request.validatorPubkey = some position)
      (checked : liftAccessor (liftArith (Uint64.ofNatChecked position.val)) = .ok index)
      (credentials : (hasExecutionWithdrawalCredential s.validators.data[position] &&
        credentialAddress s.validators.data[position].withdrawalCredentials ==
          request.sourceAddress) = true)
      (allowed : canRequest config s s.validators.data[position] = .ok true) :
      WithdrawalAccepted config s request index s.validators.data[position] := by
    have value :=
      (Uint64.ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp checked))).2
    simp only [Bool.and_eq_true, beq_iff_eq] at credentials
    exact ⟨by simp [located, value], getElem?_toNat_of_ofNatChecked checked, credentials.1,
      credentials.2, allowed⟩
  -- Before PQ the cases are those of the request rules.
  by_cases before : fork < .pq
  · rcases withdrawalRequest_cases before ok with rfl | exit | withdrawal
    · exact .inl rfl
    · exact .inr (.inr (.inl exit))
    · exact .inr (.inr (.inr withdrawal))
  have pq : .pq ≤ fork := Nat.le_of_not_lt before
  unfold processWithdrawalRequest at ok
  simp only [pq, decide_true, Bool.true_and, bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals try first
    | (cases ok; exact .inl rfl)
    | (cases ok; done)
  -- From PQ, a full exit request of a reserve validator exits it at once.
  · cases ok
    rename_i ran exited
    exact .inr (.inl ⟨pq, _, (liftAccessor_ok.mp ran).trans
      (congrArg Except.ok (Prod.ext rfl exited))⟩)
  all_goals
    subst_vars
    have acceptedHere := accepted ‹findValidatorByPubkey _ _ = some _›
      ‹liftAccessor (liftArith (Uint64.ofNatChecked _)) = _›
      (by assumption) (by assumption)
    first
      | guard_hyp ok : liftAccessor (initiateValidatorExit _ _ _) = _
        exact .inr (.inr (.inl ⟨_, _, acceptedHere, liftAccessor_ok.mp ok⟩))
      | exact .inr (.inr (.inr ⟨_, _, _, acceptedHere, ok⟩))

/-- From PQ, an exit request keeps the state, exits a reserve validator, or starts an exit. -/
private theorem pendingTail_processVoluntaryExitRequest {config : Config}
    {state after : BeaconState preset fork} {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    {count : Nat} {epoch : Epoch}
    (run : processVoluntaryExitRequest config state pq request = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  rcases processVoluntaryExitRequest_cases run with rfl | ⟨_, reserve⟩ | ⟨_, exited⟩
  · exact tail
  · exact pendingTail_initiateReserveExit reserve tail
  · exact pendingTail_initiateValidatorExit exited tail

/-- Withdrawal requests preserve pending activation fields in every successful case. -/
private theorem pendingTail_processWithdrawalRequest {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} {count : Nat} {epoch : Epoch}
    (run : processWithdrawalRequest config state electra request = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  rcases withdrawalRequest_cases_atFork run with rfl | ⟨-, _, reserve⟩ | ⟨_, _, _, exited⟩ |
    ⟨_, _, _, _, withdrawn⟩
  · exact tail
  · exact pendingTail_initiateReserveExit reserve tail
  · exact pendingTail_initiateValidatorExit exited tail
  · exact pendingTail_of_validators
      (congrArg (·.data) (requestPartialWithdrawal_kept withdrawn).1) tail

/-- Switching credentials and queueing excess balance preserve pending activation fields. -/
private theorem pendingTail_switchToCompoundingValidator
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {count : Nat} {epoch : Epoch}
    (run : switchToCompoundingValidator state electra index = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  obtain ⟨switch, rfl⟩ := switchToCompoundingValidator_steps run
  have set := switch.switchedOk
  rw [setValidator_eq_setValidatorAt] at set
  have read : getValidatorAt state index.toNat = .ok switch.validator := by
    rw [← getValidator_eq_getValidatorAt]
    exact switch.validatorOk
  exact pendingTail_of_validators
    (congrArg (·.data) (queueExcessActiveBalance_validators switch.queuedOk))
    (pendingTail_setValidatorAt read set rfl rfl tail)

/-- Consolidation queueing changes exit fields, not pending activation fields. -/
private theorem pendingTail_queueConsolidation {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index target : ValidatorIndex} {source : Validator} {count : Nat} {epoch : Epoch}
    (found : state.validators.data[index.toNat]? = some source)
    (run : queueConsolidation config state electra index source target = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  obtain ⟨done, rfl⟩ := queueConsolidation_steps run
  have set := done.writtenOk
  rw [setValidator_eq_setValidatorAt] at set
  exact pendingTail_of_validators (state := done.written) rfl
    (pendingTail_setValidatorAt (old := source)
      (by rw [← getValidator_eq_getValidatorAt]; exact getValidator_eq_ok_iff.mpr found) set rfl
      rfl (pendingTail_of_validators rfl tail))

/-- Every successful consolidation request preserves the pending activation suffix. -/
private theorem pendingTail_processConsolidationRequest {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {count : Nat} {epoch : Epoch}
    (run : processConsolidationRequest config state electra request = .ok after)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  rcases consolidationRequest_cases run with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact tail
  · exact pendingTail_switchToCompoundingValidator switched tail
  · exact pendingTail_queueConsolidation accepted.sourceAt queued tail

/-- From PQ, a replacement keeps the tail, since the entrant activates late.

The outgoing signer keeps its activation, and becomes eligible only at the late handover. -/
private theorem pendingTail_replaceSmallest (pq : .pq ≤ fork) {churn amount forkEpoch : UInt64}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {path : PqDeposits.Admission}
    {won : Bool} {state after : BeaconState preset fork} {count : Nat} {epoch : Epoch}
    (run : PqDeposits.replaceSmallest churn state electra index amount path forkEpoch =
      .ok (after, won))
    (boundary : epoch ≤ getCurrentEpoch state) (tail : PendingTail count epoch state) :
    PendingTail count epoch after ∧ after.slot = state.slot := by
  unfold PqDeposits.replaceSmallest at run
  split at run
  · cases run; exact ⟨tail, rfl⟩
  split at run
  · rename_i old i chosen
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨mid, booked⟩, scheduled, _, set, rfl, _⟩ := run
    have read := (PqDeposits.replacementTarget_best chosen).1
    unfold PqDeposits.schedule at scheduled
    obtain ⟨⟨moved, movedEpoch⟩, move, rest⟩ := bind_ok_iff.mp scheduled
    obtain ⟨movedTail, movedSlot, late⟩ := pendingTail_moveToActiveValidator pq move boundary tail
    obtain ⟨_, entered, _, final, activation, -⟩ := PqDeposits.moveToActiveValidator_entry move
    have midFacts : PendingTail count epoch mid ∧ mid.slot = state.slot ∧ booked = movedEpoch := by
      cases path
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
        obtain ⟨entrant, found, _, _, _, write, same, bookedEq⟩ := rest
        subst same
        have write' := write
        obtain ⟨_, rfl⟩ := setValidator_ok write
        rw [found] at final
        cases final
        rw [setValidator_eq_setValidatorAt] at write'
        rw [getValidator_eq_getValidatorAt] at found
        exact ⟨pendingTail_setValidatorAt_of found write'
          (fun _ => Or.inr ⟨pq, activation ▸ late⟩) movedTail, movedSlot, bookedEq.symm⟩
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
        obtain ⟨rfl, rfl⟩ := rest
        exact ⟨movedTail, movedSlot, rfl⟩
    obtain ⟨midTail, midSlot, rfl⟩ := midFacts
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    refine ⟨fun other validator lower found => ?_, midSlot⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at found
    split at found
    · -- The outgoing signer keeps its activation and is eligible only at the handover.
      rename_i same
      subst same
      cases found
      have later : epoch < booked := UInt64.lt_iff_toNat_lt.mpr (by omega)
      exact TailEntry.of_eligible (old := old) later rfl (tail _ old lower read)
    · exact midTail other validator lower found
  · cases run; exact ⟨tail, rfl⟩

/-- From PQ, a pending deposit keeps the slot and the pending suffix.

A top-up credits a known key, and may return a refill candidate through a replacement.

A new key is appended, and it exits at once unless it wins admission.

A new key that wins admission activates late, by a replacement. -/
private theorem pendingTail_applyPendingDepositPq {config : Config} {checks : SignatureChecks}
    {pq : .pq ≤ fork} {state after : BeaconState preset fork} {deposit : PendingDeposit}
    {count : Nat} {epoch : Epoch}
    (run : applyPendingDepositPq config checks state pq deposit = .ok after)
    (boundary : epoch ≤ getCurrentEpoch state) (finite : epoch < FAR_FUTURE_EPOCH)
    (tail : PendingTail count epoch state) :
    after.slot = state.slot ∧ PendingTail count epoch after := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨index, _, top⟩ := run
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
    have creditedSlot : credited.slot = state.slot := by
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit
      rfl
    have creditedTail := pendingTail_of_validators
      (congrArg (·.data) (increaseBalance_validators credit)) tail
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replace, rfl⟩ := rest
      obtain ⟨replacedTail, replacedSlot⟩ := pendingTail_replaceSmallest pq replace
        (by simpa only [getCurrentEpoch, creditedSlot] using boundary) creditedTail
      exact ⟨replacedSlot.trans creditedSlot, replacedTail⟩
    · cases rest
      exact ⟨creditedSlot, creditedTail⟩
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest
    exact ⟨rfl, tail⟩
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, _, added, add, entrant, found, branch⟩ := rest
  have addedSlot : added.slot = state.slot := addValidatorToRegistry_slot add
  have addedTail := pendingTail_addValidator add finite tail
  have exits {t : BeaconState preset fork} (exit : (do
      let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch state)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { entrant with exitEpoch := getCurrentEpoch state, withdrawableEpoch := w })) = .ok t) :
      t.slot = state.slot ∧ PendingTail count epoch t := by
    simp only [bind_ok_iff, liftAccessor_ok] at exit
    obtain ⟨_, _, set⟩ := exit
    have write := set
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rw [setValidator_eq_setValidatorAt] at write
    rw [getValidator_eq_getValidatorAt] at found
    exact ⟨addedSlot, pendingTail_setValidatorAt found write rfl rfl addedTail⟩
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
    cases won
    · exact exits finish
    cases finish
    -- The admission activates the entry late, and the registration keeps the registry.
    obtain ⟨scheduledTail, scheduledSlot⟩ := pendingTail_replaceSmallest pq replace
      (by simpa only [getCurrentEpoch, addedSlot] using boundary) addedTail
    exact ⟨scheduledSlot.trans addedSlot, pendingTail_of_validators rfl scheduledTail⟩
  · exact exits branch

/-- Processing an epoch's pending deposits preserves the pending suffix. -/
private theorem pendingTail_processPendingDeposits {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {count : Nat} {epoch : Epoch}
    (run : processPendingDeposits config checks state electra = .ok after)
    (finite : epoch < FAR_FUTURE_EPOCH) (tail : PendingTail count epoch state) :
    PendingTail count epoch after := by
  obtain ⟨record, rfl⟩ := processPendingDeposits_applied run
  -- Each deposit applied keeps the suffix, and the writes after them keep the registry.
  exact pendingTail_of_validators rfl (foldlM_ok_invariant (PendingTail count epoch)
    (fun _ _ _ holds ok => pendingTail_applyPendingDeposit ok finite holds) tail record.applies :)

/-- An active entry cannot belong to the unassigned suffix, even for a future query epoch. -/
private theorem active_before_pendingTail {state : BeaconState preset fork}
    {epoch boundary : Epoch} {count position : Nat}
    (tail : PendingTail count boundary state)
    (early : .pq ≤ fork →
      epoch.toNat < boundary.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
    (active : isActiveAt state epoch position = true) : position < count := by
  -- A pending entry is never active, and from PQ a late entry is not active yet at the epoch.
  obtain ⟨validator, found, active⟩ := isActiveAt_eq_true_iff.mp active
  by_contra outside
  rcases tail position validator (Nat.le_of_not_gt outside) found with ⟨_, pending⟩ | ⟨pq, late⟩
  · exact Internal.assigned_of_active active pending
  · simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    have started := UInt64.le_iff_toNat_le.mp active.1
    have bound := early pq
    omega

/-- A registry at least as long as the boundary position holds each active position.

Before PQ the position may be active at any epoch.

From PQ the epoch must be less than `MAX_SEED_LOOKAHEAD + 1` epochs past the boundary epoch. -/
theorem active_registry_of_pendingTail {state cached : BeaconState preset fork}
    {epoch boundary : Epoch} {count : Nat}
    (tail : PendingTail count boundary state) (contains : count ≤ cached.validators.data.size)
    (early : .pq ≤ fork →
      epoch.toNat < boundary.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
    {position : Nat} (active : isActiveAt state epoch position = true) :
    ∃ validator, cached.validators.data[position]? = some validator := by
  have inside := Nat.lt_of_lt_of_le (active_before_pendingTail tail early active) contains
  exact ⟨cached.validators.data[position], Array.getElem?_eq_getElem inside⟩

/-- Execution requests preserve the pending suffix through their three actual folds. -/
private theorem pendingTail_processExecutionRequests {config : Config}
    {source after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam} {boundary : Epoch} {count : Nat}
    (run : processExecutionRequests config source body electra = .ok after)
    (tail : PendingTail count boundary source) : PendingTail count boundary after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at run
  obtain ⟨requested, requestRun, withdrawn, withdrawalRun, consolidationRun⟩ := run
  have requestedTail := foldlM_ok_invariant (PendingTail count boundary)
    (fun _ _ _ holds ok => pendingTail_of_validators
      (congrArg (·.data) (processDepositRequest_registry_balances ok).1) holds) tail requestRun
  have withdrawnTail := foldlM_ok_invariant (PendingTail count boundary)
    (fun _ _ _ holds ok => pendingTail_processWithdrawalRequest ok holds)
    requestedTail withdrawalRun
  exact foldlM_ok_invariant (PendingTail count boundary)
    (fun _ _ _ holds ok => pendingTail_processConsolidationRequest ok holds)
    withdrawnTail consolidationRun

/-- The operations of a block preserve the pending suffix. -/
private theorem pendingTail_processOperations {config : Config} {checks : SignatureChecks}
    {source after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {parentSlot : Slot} {boundary : Epoch} {count : Nat}
    (run : processOperations config checks source body parentSlot = .ok after)
    (finite : boundary < FAR_FUTURE_EPOCH) (tail : PendingTail count boundary source) :
    PendingTail count boundary after := by
  let R := fun (s t : BeaconState preset fork) =>
    PendingTail count boundary s → PendingTail count boundary t
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of R (fun _ tail => tail) (fun one two tail => two (one tail))
      (fun ok tail => pendingTail_processDeposit ok finite tail)
      (fun ok tail => pendingTail_processVoluntaryExit ok tail)
      (fun ok tail => pendingTail_processBlsToExecutionChange ok tail)
      (fun ok tail => pendingTail_processExecutionRequests ok tail) run
  have proposerTail := foldlM_ok_invariant (PendingTail count boundary)
    (fun _ _ _ held ok => pendingTail_processProposerSlashing ok held) tail proposersOk
  have slashingTail := foldlM_ok_invariant (PendingTail count boundary)
    (fun _ _ _ held ok => pendingTail_processAttesterSlashing ok held) proposerTail slashingsOk
  exact rest (foldlM_ok_invariant (PendingTail count boundary)
    (fun _ _ _ held ok => pendingTail_of_validators
      (congrArg (·.data) (processAttestation_registry ok).1) held) slashingTail attestedOk)

/-- A block transports its input pending tail.

From Gloas the requests of the parent payload run first, and they keep the pending tail.

The rest of the execution prefix and the sync aggregate keep the registry.

Boundary applicability remains an input. -/
private theorem pendingTail_processBlock {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {source after : BeaconState preset fork}
    {block : BeaconBlock preset fork} {boundary : Epoch} {count : Nat}
    (run : processBlock config checks engine source block = .ok after)
    (finite : boundary < FAR_FUTURE_EPOCH) (tail : PendingTail count boundary source) :
    PendingTail count boundary after := by
  obtain ⟨input, operated, started, operations, _, synced⟩ := processBlock_operationsInput run
  have inputTail : PendingTail count boundary input :=
    started.step_of (fun s t => PendingTail count boundary s → PendingTail count boundary t)
      (fun _ tail => tail) (fun one two tail => two (one tail))
      (fun _ ok => processParentExecutionPayload_step_of
        (fun s t => PendingTail count boundary s → PendingTail count boundary t)
        (fun _ tail => tail) (fun one two tail => two (one tail))
        (fun _ same tail => pendingTail_of_validators (congrArg (·.data) same) tail)
        (fun ok tail => pendingTail_processWithdrawalRequest ok tail)
        (fun ok tail => pendingTail_processConsolidationRequest ok tail)
        (fun ok tail => pendingTail_processVoluntaryExitRequest ok tail) ok)
      (fun headed tail => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact tail)
      (fun _ executed tail =>
        pendingTail_of_validators (congrArg (·.data) (processBlockExecution_validators executed))
          tail)
      (fun revealed tail => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact tail)
      (fun _ voted tail => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        exact pendingTail_of_validators (by rw [← rest]) tail) tail
  have same : after.validators = operated.validators := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      rfl
    · cases synced; rfl
  exact pendingTail_of_validators (congrArg (·.data) same)
    (pendingTail_processOperations operations finite inputTail)

/-- From Electra the pending deposits keep the pending suffix.

From PQ each deposit keeps the slot, so every deposit sees a current epoch at or after the epoch. -/
private theorem pendingTail_processPendingDepositsAtFork {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {count : Nat} {epoch : Epoch}
    (run : processPendingDepositsAtFork config checks state electra = .ok after)
    (boundary : epoch ≤ getCurrentEpoch state) (finite : epoch < FAR_FUTURE_EPOCH)
    (tail : PendingTail count epoch state) : PendingTail count epoch after := by
  unfold processPendingDepositsAtFork at run
  split at run
  · have kept := processPendingDeposits_of
      (fun s t => epoch ≤ getCurrentEpoch s → PendingTail count epoch s →
        t.slot = s.slot ∧ PendingTail count epoch t)
      (fun _ _ held => ⟨rfl, held⟩)
      (fun one two bound held => by
        obtain ⟨same, middle⟩ := one bound held
        obtain ⟨last, final⟩ := two (by simpa only [getCurrentEpoch, same] using bound) middle
        exact ⟨last.trans same, final⟩)
      (fun ok bound held => pendingTail_applyPendingDepositPq ok bound finite held)
      (fun _ _ _ _ held => ⟨rfl, pendingTail_of_validators rfl held⟩) run
    exact (kept boundary tail).2
  · exact pendingTail_processPendingDeposits run finite tail

/-- Every stage after justification preserves the slot and the finalized checkpoint exactly. -/
private theorem frame_epochStage {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {source after : BeaconState preset fork}
    (run : EpochStage.action config checks stage source = .ok after)
    (other : stage ≠ .justification) :
    after.slot = source.slot ∧ after.finalizedCheckpoint = source.finalizedCheckpoint := by
  have edge := EpochStage.action_cases.mp run
  by_cases deposits : stage = .pendingDeposits
  · subst stage
    simp only [EpochStage.Edge] at edge
    split at edge
    · have frame := mutatorEpochFrameLaws.processPendingDepositsAtFork edge
      exact ⟨frame.slot, frame.finalized⟩
    · exact edge ▸ ⟨rfl, rfl⟩
  by_cases payments : stage = .payments
  · subst stage
    simp only [EpochStage.Edge] at edge
    split at edge
    · have frame := frame_processBuilderPendingPayments edge
      exact ⟨frame.slot, frame.finalized⟩
    · exact edge ▸ ⟨rfl, rfl⟩
  by_cases participation : stage = .participation
  · subst stage
    simp only [EpochStage.Edge] at edge
    split at edge
    · subst edge
      exact ⟨(frame_processParticipationFlagUpdates _ _).slot,
        (frame_processParticipationFlagUpdates _ _).finalized⟩
    · have frame := frame_processParticipationRecordUpdates edge
      exact ⟨frame.slot, frame.finalized⟩
  have frame := mutatorEpochFrameLaws.toEpochStepLaws.epochEdge
    ⟨other, payments, participation, deposits⟩ run
  exact ⟨frame.slot, frame.finalized⟩

/-- Every stage other than justification and the registry preserves the pending tail. -/
private theorem pendingTail_epochStage {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {source after : BeaconState preset fork} {count : Nat} {epoch : Epoch}
    (run : EpochStage.action config checks stage source = .ok after)
    (other : stage ≠ .registry) (boundary : epoch ≤ getCurrentEpoch source)
    (finite : epoch < FAR_FUTURE_EPOCH)
    (tail : PendingTail count epoch source) : PendingTail count epoch after := by
  have edge := EpochStage.action_cases.mp run
  cases stage
  case registry => exact absurd rfl other
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact pendingTail_processPendingDepositsAtFork edge boundary finite tail
    · exact edge ▸ tail
  case effectiveBalances => exact pendingTail_processEffectiveBalanceUpdates edge tail
  all_goals
    exact pendingTail_of_validators
      (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)) tail

/-- A schedule without justification or registry updates transports the pending tail.

Its stages keep the slot, so the epoch stays at or before the current one. -/
private theorem pendingTail_epochTrace {config : Config} {checks : SignatureChecks}
    {stages : List EpochStage} {source after : BeaconState preset fork}
    {count : Nat} {epoch : Epoch}
    (trace : EpochTrace (EpochStage.action config checks) stages source after)
    (other : ∀ stage ∈ stages, stage ≠ .registry ∧ stage ≠ .justification)
    (boundary : epoch ≤ getCurrentEpoch source) (finite : epoch < FAR_FUTURE_EPOCH)
    (tail : PendingTail count epoch source) : PendingTail count epoch after := by
  have kept := trace.transport
    (fun s t => epoch ≤ getCurrentEpoch s → PendingTail count epoch s →
      epoch ≤ getCurrentEpoch t ∧ PendingTail count epoch t)
    (fun _ bound holds => ⟨bound, holds⟩)
    (fun one two bound holds => by
      obtain ⟨middle, held⟩ := one bound holds
      exact two middle held)
    (fun stage member _ _ run bound holds =>
      ⟨by simpa only [getCurrentEpoch, (frame_epochStage run (other stage member).2).1] using bound,
        pendingTail_epochStage run (other stage member).1 bound finite holds⟩)
  exact (kept boundary tail).2

/-- The actual epoch prefix keeps the registry and slot, including the reward stages.

From PQ the reserve rewards only credit balances. -/
private theorem epochPrefix_kept {config : Config} {checks : SignatureChecks}
    {source ready : BeaconState preset fork}
    (beforeRegistry : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .reserveRewards] source ready) :
    ready.validators = source.validators ∧ ready.slot = source.slot := by
  apply beforeRegistry.transport
    (fun (s t : BeaconState preset fork) => t.validators = s.validators ∧ t.slot = s.slot)
    (fun _ => ⟨rfl, rfl⟩)
    (fun {a b c} (one : b.validators = a.validators ∧ b.slot = a.slot)
      (two : c.validators = b.validators ∧ c.slot = b.slot) =>
      ⟨two.1.trans one.1, two.2.trans one.2⟩)
  intro stage member s t run
  have edge := EpochStage.action_cases.mp run
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  case inr.inr.inr =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processReserveRewards_rel (fun s t => t.validators = s.validators ∧ t.slot = s.slot)
        (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
        (fun h => ⟨increaseBalance_validators h, by
          obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp h; rfl⟩) edge
    · subst edge; exact ⟨rfl, rfl⟩
  all_goals first
    | rw [processRewardsAndPenalties_frame edge]; exact ⟨rfl, rfl⟩
    | exact ⟨edge.validators_eq ⟨nofun, nofun, nofun⟩,
        (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2⟩

/-- Every stage after justification preserves the finalized checkpoint exactly. -/
private theorem finalized_epochTrace {config : Config} {checks : SignatureChecks}
    {stages : List EpochStage} {source after : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages source after)
    (other : ∀ stage ∈ stages, stage ≠ .justification) :
    after.finalizedCheckpoint = source.finalizedCheckpoint :=
  trace.transport
    (fun (s t : BeaconState preset fork) => t.finalizedCheckpoint = s.finalizedCheckpoint)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun stage member _ _ run => (frame_epochStage run (other stage member)).2)

/-- The output finalized bound suffices to preserve the tail through an epoch. -/
private theorem pendingTail_processEpoch
    {config : Config} {checks : SignatureChecks}
    {source after : BeaconState preset fork}
    {boundEpoch : Epoch} {count : Nat}
    (run : processEpoch config checks source = .ok after)
    (boundary : boundEpoch ≤ getCurrentEpoch source)
    (finalized : after.finalizedCheckpoint.epoch ≤ boundEpoch)
    (finite : boundEpoch < FAR_FUTURE_EPOCH) (tail : PendingTail count boundEpoch source) :
    PendingTail count boundEpoch after := by
  obtain ⟨ready, registered, beforeRegistry, registry, suffix⟩ := processEpoch_registryCut run
  obtain ⟨validators, slot⟩ := epochPrefix_kept beforeRegistry
  have readyTail := pendingTail_of_validators (congrArg (·.data) validators) tail
  have readyBound : boundEpoch ≤ getCurrentEpoch ready := by
    simpa only [getCurrentEpoch, slot] using boundary
  have same := finalized_epochTrace
    (EpochTrace.cons ((EpochStage.action_cases (stage := .registry)).mpr registry) suffix)
    (by simp [EpochStage.middleStages, EpochStage.tailStages])
  have readyFinalized : ready.finalizedCheckpoint.epoch ≤ boundEpoch := by
    simpa only [same] using finalized
  exact pendingTail_epochTrace suffix
    (by simp [EpochStage.middleStages, EpochStage.tailStages])
    (by
      simpa only [getCurrentEpoch, (frame_epochStage
        ((EpochStage.action_cases (checks := checks) (stage := .registry)).mpr registry)
          nofun).1] using readyBound)
    finite
    (pendingTail_processRegistryUpdates registry readyBound readyFinalized readyTail)

/-- Reduce a slot step to its cache, optional epoch and final slot write. -/
private theorem advanceSlot_transport {config : Config} {checks : SignatureChecks}
    {source after : BeaconState preset fork} (P : BeaconState preset fork → Prop)
    (run : advanceSlot config checks source = .ok after)
    (finish : ∀ next cached epoched, processSlot source = .ok cached →
      after = { epoched with slot := next } →
      (processEpoch config checks cached = .ok epoched ∨ epoched = cached) → P after) :
    P after := by
  obtain ⟨slotRun, result⟩ := advanceSlot_steps run
  apply finish slotRun.next slotRun.cached slotRun.epoched slotRun.cachedOk result
  exact (epochIfLast_cases slotRun.epochedOk).imp And.right And.right

/-- The actual cache, optional epoch and slot increment preserve the pending suffix. -/
private theorem pendingTail_advanceSlot {config : Config} {checks : SignatureChecks}
    {source after : BeaconState preset fork}
    {boundEpoch : Epoch} {count : Nat}
    (run : advanceSlot config checks source = .ok after)
    (boundary : boundEpoch ≤ getCurrentEpoch source)
    (finalized : after.finalizedCheckpoint.epoch ≤ boundEpoch)
    (finite : boundEpoch < FAR_FUTURE_EPOCH) (tail : PendingTail count boundEpoch source) :
    PendingTail count boundEpoch after := by
  apply advanceSlot_transport (PendingTail count boundEpoch) run
  intro next cached epoched cacheOk result epochStep
  subst after
  obtain ⟨_, cacheEq⟩ := processSlot_ok cacheOk
  have cachedTail : PendingTail count boundEpoch cached :=
    pendingTail_of_validators (by rw [cacheEq]) tail
  have epochedTail : PendingTail count boundEpoch epoched := by
    rcases epochStep with epochOk | rfl
    · apply pendingTail_processEpoch epochOk ?_ finalized finite cachedTail
      simpa only [getCurrentEpoch, cacheEq] using boundary
    · exact cachedTail
  exact epochedTail

/-- The shared successful-slot traversal preserves the tail using its output finalized bound. -/
private theorem pendingTail_processSlots {config : Config} {checks : SignatureChecks}
    {source after : BeaconState preset fork} {slot : Slot} {boundEpoch : Epoch} {count : Nat}
    (holds : Invariant source) (run : processSlots config checks source slot = .ok after)
    (boundary : boundEpoch ≤ getCurrentEpoch source)
    (finalized : after.finalizedCheckpoint.epoch ≤ boundEpoch)
    (finite : boundEpoch < FAR_FUTURE_EPOCH) (tail : PendingTail count boundEpoch source) :
    PendingTail count boundEpoch after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at run
  obtain ⟨_, _, advanced⟩ := run
  let R := fun (s t : BeaconState preset fork) =>
    getCurrentEpoch s ≤ getCurrentEpoch t ∧
      (boundEpoch ≤ getCurrentEpoch s → t.finalizedCheckpoint.epoch ≤ boundEpoch →
        PendingTail count boundEpoch s → PendingTail count boundEpoch t)
  have refl : ∀ s, R s s := fun _ => ⟨UInt64.le_refl _, fun _ _ held => held⟩
  have trans : ∀ {s m t}, m.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch →
      R s m → R m t → R s t := by
    intro s m t ordered one two
    exact ⟨UInt64.le_trans one.1 two.1, fun low high held =>
      two.2 (UInt64.le_trans low one.1) high
        (one.2 low (UInt64.le_trans ordered high) held)⟩
  have step : ∀ {s t}, Invariant s → advanceSlot config checks s = .ok t → R s t := by
    intro s t _ ok
    exact ⟨(runKept_advanceSlot ok).later, fun low high held =>
      pendingTail_advanceSlot ok low high finite held⟩
  exact (advanceSlots_invariant_of R refl trans step holds advanced).2.2.2 boundary finalized tail

/-- A successful state transition transports its pre-slot input pending tail.

The invariant and the finalized bound are inputs. -/
private theorem pendingTail_stateTransition {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {source after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validate : Bool}
    {boundary : Epoch} {count : Nat} (holds : Invariant source)
    (run : stateTransition config checks engine source signed validate = .ok after)
    (low : boundary ≤ getCurrentEpoch source)
    (finalized : after.finalizedCheckpoint.epoch ≤ boundary)
    (finite : boundary < FAR_FUTURE_EPOCH) (tail : PendingTail count boundary source) :
    PendingTail count boundary after := by
  obtain ⟨steps, rfl⟩ := stateTransition_steps run
  have advancedFinalized : steps.advanced.finalizedCheckpoint.epoch ≤ boundary := by
    simpa only [(frame_processBlock steps.processedOk).finalized] using finalized
  exact pendingTail_processBlock steps.processedOk finite
    (pendingTail_processSlots holds steps.advancedOk low advancedFinalized finite tail)

/-- The second state follows the first without moving the current epoch back.

From an invariant state, the second is invariant and has no lower finalized epoch.

It also keeps each pending tail at an epoch at most the current epoch of the first.

That epoch must be at least the finalized epoch of the second. -/
def PendingTailRun (count : Nat) (epoch : Epoch)
    (s t : BeaconState preset fork) : Prop :=
    getCurrentEpoch s ≤ getCurrentEpoch t ∧
      (Invariant s → Invariant t ∧ s.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch ∧
        (epoch ≤ getCurrentEpoch s → t.finalizedCheckpoint.epoch ≤ epoch →
          PendingTail count epoch s → PendingTail count epoch t))

/-- Each state is related to itself. -/
theorem PendingTailRun.refl {count : Nat} {epoch : Epoch}
    (s : BeaconState preset fork) : PendingTailRun count epoch s s :=
  ⟨UInt64.le_refl _, fun inv => ⟨inv, UInt64.le_refl _, fun _ _ tail => tail⟩⟩

/-- Two consecutive related runs give a related run. -/
theorem PendingTailRun.trans {count : Nat} {epoch : Epoch}
    {s m t : BeaconState preset fork}
    (one : PendingTailRun count epoch s m) (two : PendingTailRun count epoch m t) :
    PendingTailRun count epoch s t := by
  refine ⟨UInt64.le_trans one.1 two.1, fun inv => ?_⟩
  obtain ⟨middle, firstFinalized, firstTail⟩ := one.2 inv
  obtain ⟨last, secondFinalized, secondTail⟩ := two.2 middle
  exact ⟨last, UInt64.le_trans firstFinalized secondFinalized, fun low high tail =>
    secondTail (UInt64.le_trans low one.1) high
      (firstTail low (UInt64.le_trans secondFinalized high) tail)⟩

/-- Processing slots relates its input and output, for a finite epoch. -/
theorem pendingTailRun_processSlots {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {slot : Slot} {epoch : Epoch} {count : Nat}
    (finite : epoch < FAR_FUTURE_EPOCH)
    (ok : processSlots config checks s slot = .ok t) : PendingTailRun count epoch s t := by
  refine ⟨(runKept_processSlots ok).later, fun inv => ?_⟩
  obtain ⟨afterInv, ordered⟩ := processSlots_invariant inv ok
  exact ⟨afterInv, ordered, fun low high tail =>
    pendingTail_processSlots inv ok low high finite tail⟩

/-- A block relates its input and output, for a finite epoch. -/
theorem pendingTailRun_processBlock {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork} {epoch : Epoch} {count : Nat}
    (finite : epoch < FAR_FUTURE_EPOCH)
    (ok : processBlock config checks engine s block = .ok t) : PendingTailRun count epoch s t := by
  have frame := frame_processBlock ok
  refine ⟨(runKept_processBlock ok).later, fun inv =>
    ⟨frame.invariant inv, ?_,
      fun _ _ tail => pendingTail_processBlock ok finite tail⟩⟩
  rw [frame.finalized]
  exact UInt64.le_refl _

/-- A state transition relates its input and output, for a finite epoch. -/
theorem pendingTailRun_stateTransition {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {epoch : Epoch} {count : Nat}
    (finite : epoch < FAR_FUTURE_EPOCH)
    (ok : stateTransition config checks engine s signed true = .ok t) :
    PendingTailRun count epoch s t := by
  refine ⟨(runKept_stateTransition ok).later, fun inv => ?_⟩
  obtain ⟨afterInv, ordered⟩ := stateTransition_invariant inv ok
  exact ⟨afterInv, ordered, fun low high tail =>
    pendingTail_stateTransition inv ok low high finite tail⟩

end EthLib.Consensus
