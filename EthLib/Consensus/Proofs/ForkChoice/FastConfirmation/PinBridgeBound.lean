module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBridgePrice
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.SlashedFlags

/-!
# The finalized-state envelope covers the bridge's exposed event keys

A charged admission or displacement is active and unslashed at the epoch the update writes.

Permanent slashing and assigned exits exclude keys already slashed or exited at the origin.

Queue validity and the default effective-balance read exclude keys absent at the origin.

Thus the restricted event sum is at most the call-readable envelope's charge.

This comparison does not bound the price gap or native departure-credit repricing.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinBridge

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The envelope and queue ledger read the same per-key amount at the call's cutoff. -/
theorem partialDueAmount_eq_dueAmount (call fin : BeaconState preset fork)
    (electra : .pectra ≤ fork) (v : ValidatorIndex) :
    pinPartialDueAmount call fin v.toNat =
      PinPartialQueue.dueAmount ((getCurrentEpoch call).toNat + 1) v
        (fin.pendingPartialWithdrawals electra).data.toList := by
  simp [pinPartialDueAmount, pinPartialsDue, electra, PinPartialQueue.dueAmount,
    List.filter_filter, UInt64.toNat_inj]

/-- A branch ending no later than the next epoch consumes no core update. -/
theorem updates_nil_of_next_epoch {split last : BeaconState preset fork} (pq : .pq ≤ fork)
    {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates)
    (short : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch split).toNat + 1) :
    updates = [] := by
  obtain ⟨mid, run, churn, ledger, _, epoch⟩ := branch
  have length := ledger.length
  have zero : updates.length = 0 := by omega
  exact List.length_eq_zero_iff.mp zero

/-- At depth two neither branch consumes a core update, so its signed bridge is nonpositive. -/
theorem bridge_nonpositive_of_depth_two {fin split pulled counted : BeaconState preset fork}
    (pq : .pq ≤ fork)
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (depth : pinDepth pulled fin ≤ 2)
    (last : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {a b : List (BeaconState preset fork)}
    (branchA : PinBranchUpdates config checks pq split pulled a)
    (branchB : PinBranchUpdates config checks pq split counted b)
    (price : ValidatorIndex → Nat) (removedA removedB : Finset ValidatorIndex) :
    pinLedgerBridge config pq price a b removedA removedB ≤ 0 := by
  have before := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toSplit.chainSteps)
  dsimp only at before
  unfold pinDepth at depth
  have aNil := updates_nil_of_next_epoch pq branchA (by omega)
  have bNil := updates_nil_of_next_epoch pq branchB (by omega)
  subst a
  subst b
  simp only [pinLedgerBridge, coreAdmittedSet, coreDisplacedSet, coreAdmittedSum,
    coreDisplacedSum, coreDepartedSum, coreDepartedSlashedSum, coreDepartedUnslashedSum,
    List.map_nil, List.sum_nil, stake, Finset.sum_empty, Nat.cast_zero]
  omega

/-- An unslashed candidate at an update was unslashed and not exited at the origin. -/
private theorem input_live_at_origin {fin event : BeaconState preset fork} (pq : .pq ≤ fork)
    (input : UpdateInputOn config checks fin event)
    {i : Nat} {before after : Validator} {written : Epoch}
    (found : fin.validators.data[i]? = some before)
    (read : event.validators.data[i]? = some after)
    (active : isActiveValidator after written = true)
    (unslashed : after.slashed = false)
    (later : getCurrentEpoch fin ≤ written) :
    before.slashed = false ∧ getCurrentEpoch fin < before.exitEpoch := by
  obtain ⟨state, slotRun, next, ⟨run⟩, _, head, _⟩ := input
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cachedValidators : slotRun.cached.validators = state.validators := by rw [cachedEq]
  have life : RegistryLifecycle fin event := by
    apply (run.registryLifecycle_of_pq (Nat.le_trans (by decide) pq)).trans
    apply (RegistryLifecycle.of_data (congrArg (·.data) cachedValidators)).trans
    exact head.transport RegistryLifecycle .refl (fun a b => a.trans b)
      (fun _ _ _ _ ok => (EpochStage.action_cases.mp ok).registryLifecycle_atFork)
  have clean : before.slashed = false := by
    cases flag : before.slashed
    · rfl
    · obtain ⟨w, atW, slashed⟩ := run.slashedPersistence i before found flag
      have same := head.slashedFlagAt_eq i
      simp [slashedFlagAt, read, unslashed, cachedValidators, atW, slashed] at same
  refine ⟨clean, ?_⟩
  have activeExit : written < after.exitEpoch := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact active.2
  have belowFar : (getCurrentEpoch fin).toNat < FAR_FUTURE_EPOCH.toNat := by
    have upper := after.exitEpoch.toNat_lt
    have left := UInt64.le_iff_toNat_le.mp later
    have right := UInt64.lt_iff_toNat_lt.mp activeExit
    change _ < 18446744073709551615
    omega
  by_cases assigned : before.exitEpoch = FAR_FUTURE_EPOCH
  · rw [assigned]
    exact UInt64.lt_iff_toNat_lt.mpr belowFar
  · obtain ⟨w, atW, lifecycle⟩ := life.validators i before found
    rw [read, Option.some.injEq] at atW
    subst w
    rw [lifecycle.exitEpoch assigned] at activeExit
    exact UInt64.lt_of_le_of_lt later activeExit

/-- A due queued payment or a positive origin deficit names an existing registry entry. -/
private theorem exposed_inside {call fin : BeaconState preset fork} {i : Nat}
    (holds : PartialWithdrawalsInside fin)
    (exposed : 0 < pinPartialDueAmount call fin i ∨
      preset.downwardBand < pinOriginDeficit fin i) : i < fin.validators.data.size := by
  by_contra outside
  have missing : fin.validators.data[i]? = none := Array.getElem?_eq_none (by omega)
  have deficit : pinOriginDeficit fin i = 0 := by
    simp [pinOriginDeficit, balanceAt, missing]
  have noPartials : (pinPartialsDue call fin).filter
      (fun w => w.validatorIndex.toNat = i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w member
    obtain ⟨due, same⟩ := List.mem_filter.mp member
    simp only [decide_eq_true_eq] at same
    unfold pinPartialsDue at due
    split at due
    · rename_i electra
      have queued := (List.mem_filter.mp due).1
      have inside := holds electra w (by simpa using queued)
      omega
    · simp at due
  have payment : pinPartialDueAmount call fin i = 0 := by
    simp [pinPartialDueAmount, noPartials]
  rcases exposed with exposed | exposed <;> omega

/-- An exposed candidate at an update belongs to the finalized-state envelope. -/
private theorem input_mem_envelope {call fin event : BeaconState preset fork} (pq : .pq ≤ fork)
    (input : UpdateInputOn config checks fin event) (holds : PartialWithdrawalsInside fin)
    {i : Nat} {after : Validator} {written : Epoch}
    (read : event.validators.data[i]? = some after)
    (active : isActiveValidator after written = true)
    (unslashed : after.slashed = false)
    (later : getCurrentEpoch fin ≤ written)
    (exposed : 0 < pinPartialDueAmount call fin i ∨
      preset.downwardBand < pinOriginDeficit fin i) : i ∈ pinBridgeEnvelope call fin := by
  have inside := exposed_inside holds exposed
  have found := Array.getElem?_eq_getElem inside
  have live := input_live_at_origin pq input found read active unslashed later
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr inside, by simpa [found] using And.intro live exposed⟩

/-- Each written core member outside the core read is active and unslashed at its written epoch.

It is an entrant, so a candidate.

A member of the core read can stay slashed until its exit epoch (pq-orbit 5f07d0fe8).

So the written core as a whole need not be unslashed.
-/
private theorem written_live (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {u after : BeaconState preset fork} {pq : .pq ≤ fork}
    (ok : processAttestingSetUpdate config u pq = .ok after) :
    (getCurrentEpoch u).toNat + 2 < 2 ^ 64 ∧
    ∀ v ∈ updateWritten config pq u \ updateRead pq u, ∃ w,
      u.validators.data[v.toNat]? = some w ∧
      isActiveValidator w (getCurrentEpoch u + 2) = true ∧ w.slashed = false := by
  have writtenEq : updateWritten config pq u = heldCore pq after (getCurrentEpoch u + 2) := by
    simp [updateWritten, ok]
  rw [processAttestingSetUpdate_eq] at ok
  obtain ⟨epoch, epochOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨candidates, candidatesOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨middle, core⟩, coreOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨written, writtenOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨ring, ringOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  obtain ⟨⟨kept, rfl⟩, _, coreInside⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, _, _⟩ := computeAttestingSet_spec writtenOk
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have fits : (getCurrentEpoch u).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  have epochIs : epoch = getCurrentEpoch u + 2 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega)
  subst epochIs
  have coreEq : written.core.data.toList = core := by
    unfold computeAttestingSet at writtenOk
    obtain ⟨_, _, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedCore, storedOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, _, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, _, writtenOk⟩ := bind_ok_iff.mp writtenOk
    simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
    subst writtenOk
    exact toAttestingSetIndices_ok storedOk
  have read : getAttestingSet { { u with coreEntryBalance := fun _ => kept } with
      attestingSets := fun _ => ring } pq (getCurrentEpoch u + 2) = .ok written := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  refine ⟨fits, ?_⟩
  rw [writtenEq, heldCore_of_ok read, coreEq]
  intro v member
  obtain ⟨inCore, outside⟩ := Finset.mem_sdiff.mp member
  -- A written member outside the core read is not a retained member, so it is a candidate.
  rcases coreInside v (List.mem_toFinset.mp inCore) with candidate |
    ⟨previousEpoch, previous, -, previousEpochOk, previousOk, inPrevious, -, -⟩
  · exact (getAttestingCandidates_spec candidatesOk).2 v candidate
  · -- The core read is the set of the epoch before the written one.
    have previousEq := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp previousEpochOk)).2
    simp only [UInt64.toNat_one] at previousEq
    have previousIs : previousEpoch = getCurrentEpoch u + 1 := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega)
    subst previousIs
    have readSet : updateRead pq u = previous.core.data.toList.toFinset :=
      heldCore_of_ok previousOk
    exact absurd (readSet ▸ List.mem_toFinset.mpr inPrevious) outside

/-- Each exposed admission or displacement belongs to the finalized-state envelope. -/
private theorem event_mem_envelope {call fin event : BeaconState preset fork} (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (input : UpdateInputOn config checks fin event) (holds : PartialWithdrawalsInside fin)
    {v : ValidatorIndex}
    (charged : v ∈ updateWritten config pq event \ updateRead pq event ∨
      v ∈ updateDisplaced config pq event)
    (exposed : 0 < pinPartialDueAmount call fin v.toNat ∨
      preset.downwardBand < pinOriginDeficit fin v.toNat) :
    v.toNat ∈ pinBridgeEnvelope call fin := by
  obtain ⟨state, slotRun, next, ⟨run⟩, _, head, updated⟩ := input
  have input : UpdateInputOn config checks fin event :=
    ⟨state, slotRun, next, ⟨run⟩, by assumption, head, updated⟩
  have computed := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at computed
  obtain ⟨fits, written⟩ := written_live lookahead computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cachedSlot : slotRun.cached.slot = state.slot := by rw [cachedEq]
  have kept := (stepKeeps_epochTrace (Nat.le_trans (by decide) pq) head).2.1
  have epochEq : getCurrentEpoch event = getCurrentEpoch state := by
    simp only [getCurrentEpoch, kept, cachedSlot]
  have later : getCurrentEpoch fin ≤ getCurrentEpoch event + 2 := by
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
    dsimp only at low
    rw [← epochEq] at low
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt fits]
    omega
  obtain ⟨w, read, active, clean⟩ : ∃ w, event.validators.data[v.toNat]? = some w ∧
      isActiveValidator w (getCurrentEpoch event + 2) = true ∧ w.slashed = false := by
    rcases charged with admitted | displaced
    · exact written v admitted
    · have stays := (Finset.mem_filter.mp displaced).2.2
      unfold leftCandidates at stays
      split at stays
      · rename_i w read
        refine ⟨w, read, ?_, ?_⟩
        · cases h : isActiveValidator w (getCurrentEpoch event + 2) <;> simp_all
        · cases h : w.slashed <;> simp_all
      · simp at stays
  exact input_mem_envelope pq input holds read active clean later exposed

/-- Each update of a pin branch follows a run from the finalized state. -/
private theorem branch_input {fin split last u : BeaconState preset fork} {pq : .pq ≤ fork}
    {updates : List (BeaconState preset fork)}
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (member : u ∈ updates) : UpdateInputOn config checks fin u := by
  obtain ⟨mid, run, churn, ledger, _, _⟩ := branch
  obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨state, input, _, ⟨pre⟩⟩ := ledger.onRun i bound
  obtain ⟨slotRun, next, _, _, _, epoched, head, updated⟩ := input
  exact ⟨state, slotRun, next, ⟨toSplit.append pre⟩, epoched, head, updated⟩

/-- Each key in the admitted or displaced union occurs at an update in the list. -/
private theorem event_of_union {pq : .pq ≤ fork} {v : ValidatorIndex} :
    ∀ updates : List (BeaconState preset fork),
      v ∈ coreAdmittedSet config pq updates ∪ coreDisplacedSet config pq updates →
      ∃ u ∈ updates, v ∈ updateWritten config pq u \ updateRead pq u ∨
        v ∈ updateDisplaced config pq u := by
  intro updates
  induction updates with
  | nil => simp [coreAdmittedSet, coreDisplacedSet]
  | cons u rest ih =>
    intro member
    simp only [coreAdmittedSet, coreDisplacedSet, Finset.mem_union] at member
    rcases member with (here | later) | (here | later)
    · exact ⟨u, List.mem_cons_self, Or.inl here⟩
    · obtain ⟨w, inRest, event⟩ := ih (Finset.mem_union_left _ later)
      exact ⟨w, List.mem_cons_of_mem _ inRest, event⟩
    · exact ⟨u, List.mem_cons_self, Or.inr here⟩
    · obtain ⟨w, inRest, event⟩ := ih (Finset.mem_union_right _ later)
      exact ⟨w, List.mem_cons_of_mem _ inRest, event⟩

/-- Each exposed admitted or displaced key on a pin branch is in the origin envelope. -/
private theorem branch_mem_envelope {call fin split last : BeaconState preset fork}
    (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (holds : PartialWithdrawalsInside fin) {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates) {v : ValidatorIndex}
    (member : v ∈ coreAdmittedSet config pq updates ∪ coreDisplacedSet config pq updates)
    (exposed : 0 < pinPartialDueAmount call fin v.toNat ∨
      preset.downwardBand < pinOriginDeficit fin v.toNat) :
    v.toNat ∈ pinBridgeEnvelope call fin := by
  obtain ⟨u, inUpdates, event⟩ := event_of_union updates member
  exact event_mem_envelope pq lookahead (branch_input toSplit branch inUpdates) holds event exposed

/-- The admission and displacement keys with a due payment or an above-band origin deficit. -/
def chargedKeys (config : Config) (pq : .pq ≤ fork) (call fin : BeaconState preset fork)
    (a b : List (BeaconState preset fork)) : Finset ValidatorIndex :=
  (coreAdmittedSet config pq a ∪ coreAdmittedSet config pq b ∪
    coreDisplacedSet config pq b).filter fun v =>
      0 < pinPartialDueAmount call fin v.toNat ∨
        preset.downwardBand < pinOriginDeficit fin v.toNat

/-- The call-readable envelope covers the restricted exposure sum of both pin branches. -/
theorem restricted_sum_le {fin split pulled counted : BeaconState preset fork} (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (holds : PartialWithdrawalsInside fin) {a b : List (BeaconState preset fork)}
    (branchA : PinBranchUpdates config checks pq split pulled a)
    (branchB : PinBranchUpdates config checks pq split counted b) :
    5 * ∑ v ∈ chargedKeys config pq pulled fin a b,
      pinBridgeExposure pulled fin v.toNat ≤ pinBridgeBound pulled fin := by
  have covered : (chargedKeys config pq pulled fin a b).image UInt64.toNat ⊆
      pinBridgeEnvelope pulled fin := by
    intro i member
    obtain ⟨v, inKeys, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨event, exposed⟩ := Finset.mem_filter.mp inKeys
    rcases Finset.mem_union.mp event with ab | db
    · rcases Finset.mem_union.mp ab with aa | ba
      · exact branch_mem_envelope pq lookahead toSplit holds branchA
          (Finset.mem_union_left _ aa) exposed
      · exact branch_mem_envelope pq lookahead toSplit holds branchB
          (Finset.mem_union_left _ ba) exposed
    · exact branch_mem_envelope pq lookahead toSplit holds branchB
        (Finset.mem_union_right _ db) exposed
  have sumImage : ∑ i ∈ (chargedKeys config pq pulled fin a b).image UInt64.toNat,
      pinBridgeExposure pulled fin i = ∑ v ∈ chargedKeys config pq pulled fin a b,
        pinBridgeExposure pulled fin v.toNat :=
    Finset.sum_image (fun _ _ _ _ eq => UInt64.toNat_inj.mp eq)
  unfold pinBridgeBound
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_left
  rw [← sumImage]
  exact Finset.sum_le_sum_of_subset covered

private theorem admitted_net (pq : .pq ≤ fork) (price exposure : ValidatorIndex → Nat)
    (updates : List (BeaconState preset fork))
    (priced : ∀ u ∈ updates, ∀ v ∈ updateWritten config pq u \ updateRead pq u,
      price v ≤ effectiveBalanceNat u v + exposure v) :
    stake (fun v => price v - exposure v) (coreAdmittedSet config pq updates) ≤
      coreAdmittedSum config pq updates := by
  induction updates with
  | nil => simp [coreAdmittedSet, coreAdmittedSum, stake]
  | cons u rest ih =>
    have tail := ih (fun w hw v hv => priced w (List.mem_cons_of_mem _ hw) v hv)
    have head : stake (fun v => price v - exposure v)
        (updateWritten config pq u \ updateRead pq u) ≤ coreAdmittedAt config pq u := by
      unfold stake coreAdmittedAt
      apply Finset.sum_le_sum
      intro v hv
      have := priced u List.mem_cons_self v hv
      omega
    have combined := stake_union_le (w := fun v => price v - exposure v)
      (updateWritten config pq u \ updateRead pq u) (coreAdmittedSet config pq rest)
    simp only [coreAdmittedSet, coreAdmittedSum, List.map_cons, List.sum_cons] at *
    omega

private theorem displaced_net (pq : .pq ≤ fork) (price exposure : ValidatorIndex → Nat)
    (updates : List (BeaconState preset fork))
    (priced : ∀ u ∈ updates, ∀ v ∈ updateDisplaced config pq u,
      price v ≤ effectiveBalanceNat u v + exposure v) :
    stake (fun v => price v - exposure v) (coreDisplacedSet config pq updates) ≤
      coreDisplacedSum config pq updates := by
  induction updates with
  | nil => simp [coreDisplacedSet, coreDisplacedSum, stake]
  | cons u rest ih =>
    have tail := ih (fun w hw v hv => priced w (List.mem_cons_of_mem _ hw) v hv)
    have head : stake (fun v => price v - exposure v) (updateDisplaced config pq u) ≤
        coreDisplacedAt config pq u := by
      unfold stake coreDisplacedAt
      apply Finset.sum_le_sum
      intro v hv
      have := priced u List.mem_cons_self v hv
      omega
    have combined := stake_union_le (w := fun v => price v - exposure v)
      (updateDisplaced config pq u) (coreDisplacedSet config pq rest)
    simp only [coreDisplacedSet, coreDisplacedSum, List.map_cons, List.sum_cons] at *
    omega

private theorem stake_restore {ν : Type} (price exposure : ν → Nat) (s : Finset ν) :
    stake price s ≤ stake (fun v => price v - exposure v) s + stake exposure s := by
  unfold stake
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun v _ => by omega)

/-- Admission and displacement spend needs at most five exposures per union member.

Repeated events only increase the native sums; this does not bound departure-credit repricing. -/
theorem spend_le_native_add_five (pq : .pq ≤ fork) (price exposure : ValidatorIndex → Nat)
    (a b : List (BeaconState preset fork))
    (aa : ∀ u ∈ a, ∀ v ∈ updateWritten config pq u \ updateRead pq u,
      price v ≤ effectiveBalanceNat u v + exposure v)
    (ba : ∀ u ∈ b, ∀ v ∈ updateWritten config pq u \ updateRead pq u,
      price v ≤ effectiveBalanceNat u v + exposure v)
    (bd : ∀ u ∈ b, ∀ v ∈ updateDisplaced config pq u,
      price v ≤ effectiveBalanceNat u v + exposure v) :
    stake price (coreAdmittedSet config pq b) + 2 * stake price (coreAdmittedSet config pq a) +
        2 * stake price (coreDisplacedSet config pq b) ≤
      coreAdmittedSum config pq b + 2 * coreAdmittedSum config pq a +
        2 * coreDisplacedSum config pq b +
        5 * stake exposure (coreAdmittedSet config pq a ∪ coreAdmittedSet config pq b ∪
          coreDisplacedSet config pq b) := by
  have an := admitted_net pq price exposure a aa
  have bn := admitted_net pq price exposure b ba
  have dn := displaced_net pq price exposure b bd
  have ar := stake_restore price exposure (coreAdmittedSet config pq a)
  have br := stake_restore price exposure (coreAdmittedSet config pq b)
  have dr := stake_restore price exposure (coreDisplacedSet config pq b)
  have am := stake_mono (w := exposure)
    (S := coreAdmittedSet config pq a)
    (T := coreAdmittedSet config pq a ∪ coreAdmittedSet config pq b ∪ coreDisplacedSet config pq b)
    (by intro v h; exact Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have bm := stake_mono (w := exposure)
    (S := coreAdmittedSet config pq b)
    (T := coreAdmittedSet config pq a ∪ coreAdmittedSet config pq b ∪ coreDisplacedSet config pq b)
    (by intro v h; exact Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have dm := stake_mono (w := exposure)
    (S := coreDisplacedSet config pq b)
    (T := coreAdmittedSet config pq a ∪ coreAdmittedSet config pq b ∪ coreDisplacedSet config pq b)
    (by intro v h; exact Finset.mem_union_right _ h)
  omega

private def creditKeys (pq : .pq ≤ fork) (u : BeaconState preset fork) :
    Finset ValidatorIndex :=
  (updateRead pq u).filter fun v => leftCandidates u (getCurrentEpoch u + 2) v = true

private theorem credit_at_eq (pq : .pq ≤ fork) (u : BeaconState preset fork) :
    coreDepartedSlashedAt pq u + coreDepartedUnslashedAt pq u =
      stake (effectiveBalanceNat u) (creditKeys pq u) := by
  simp only [coreDepartedSlashedAt, coreDepartedUnslashedAt, creditKeys, stake,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases leftCandidates u (getCurrentEpoch u + 2) v <;> cases slashedIn u v <;> simp

/-- Within three epochs a branch credits each removed key at most twice.

From pq-orbit 5f07d0fe8 a slashed core member stays in the core until its exit epoch.

So it can be read, already slashed, by both updates of a branch, and each credits it.

For example, take a member of the split's next core, slashed, with its exit three epochs on.

With no displacement, both updates read it, and each credits its unchanged effective balance.

An unslashed key is credited at most once: once it leaves the candidates it leaves the core.

The per-event price comparison is still an input. -/
theorem native_credits_le_removed {split last : BeaconState preset fork} (pq : .pq ≤ fork)
    {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates)
    (short : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch split).toNat + 3)
    (price : ValidatorIndex → Nat) (removed : Finset ValidatorIndex)
    (covered : ∀ u ∈ updates, ∀ v ∈ updateRead pq u,
      leftCandidates u (getCurrentEpoch u + 2) v = true → v ∈ removed)
    (priced : ∀ u ∈ updates, ∀ v ∈ updateRead pq u,
      leftCandidates u (getCurrentEpoch u + 2) v = true → effectiveBalanceNat u v ≤ price v) :
    coreDepartedSum pq updates ≤ 2 * stake price removed := by
  have subset (u) (hu : u ∈ updates) : creditKeys pq u ⊆ removed := by
    intro v hv
    obtain ⟨read, left⟩ := Finset.mem_filter.mp hv
    exact covered u hu v read left
  have point (u) (hu : u ∈ updates) :
      coreDepartedSlashedAt pq u + coreDepartedUnslashedAt pq u ≤
        stake price (creditKeys pq u) := by
    rw [credit_at_eq]
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨read, left⟩ := Finset.mem_filter.mp hv
    exact priced u hu v read left
  obtain ⟨mid, run, churn, ledger, rest, epoch⟩ := branch
  have count := ledger.length
  have bound : updates.length ≤ 2 := by omega
  cases updates with
  | nil => simp [coreDepartedSum, coreDepartedSlashedSum, coreDepartedUnslashedSum]
  | cons u tail =>
    cases tail with
    | nil =>
      have one := (point u (by simp)).trans (stake_mono (w := price) (subset u (by simp)))
      simp only [coreDepartedSum, coreDepartedSlashedSum, coreDepartedUnslashedSum,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    | cons w tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using bound)
      subst tail
      -- Each update credits a subset of the removed keys.
      have one := (point u (by simp)).trans (stake_mono (w := price) (subset u (by simp)))
      have two := (point w (by simp)).trans (stake_mono (w := price) (subset w (by simp)))
      simp only [coreDepartedSum, coreDepartedSlashedSum, coreDepartedUnslashedSum,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega

end EthLib.Consensus.Models.Network.PinBridge
