module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBridgePrice
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.SlashedFlags

/-!
# Facts about the pin's ledger bridge

At depth 2 no core update of either branch matters, so the bridge is at most zero.

An update admits only validators that are active and unslashed there, without a booked exit.

The spend of both branches at the pin's prices is at most the ledgers' spend and the price gaps.

The charge for balance moves in the call's allowance pays for those gaps (`PinMoveDrift.lean`).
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

/-- At depth two neither branch consumes a core update, so the signed bridge is nonpositive. -/
theorem bridge_nonpositive_of_depth_two {fin split pulled counted : BeaconState preset fork}
    (pq : .pq ≤ fork)
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (depth : pinDepth pulled fin ≤ 2)
    (last : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {a b : List (BeaconState preset fork)}
    (branchA : PinBranchUpdates config checks pq split pulled a)
    (branchB : PinBranchUpdates config checks pq split counted b)
    (price : ValidatorIndex → Nat) : pinLedgerBridge config pq price a b ≤ 0 := by
  have before := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toSplit.chainSteps)
  dsimp only at before
  unfold pinDepth at depth
  have aNil := updates_nil_of_next_epoch pq branchA (by omega)
  have bNil := updates_nil_of_next_epoch pq branchB (by omega)
  subst a
  subst b
  simp [pinLedgerBridge, coreAdmittedSet, corePoppedSet, coreAdmittedSum, corePoppedSum, stake]

/-- Each written core member outside the core read is active and unslashed at its written epoch.

It is an entrant, so a candidate, and it has no booked exit.

A member of the core read can stay slashed until its exit epoch (pq-orbit 5f07d0fe8).

So the written core as a whole need not be unslashed.
-/
theorem written_live (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {u after : BeaconState preset fork} {pq : .pq ≤ fork}
    (ok : processAttestingSetUpdate config u pq = .ok after) :
    (getCurrentEpoch u).toNat + 2 < 2 ^ 64 ∧
    ∀ v ∈ updateWritten config pq u \ updateRead pq u, ∃ w,
      u.validators.data[v.toNat]? = some w ∧
      isActiveValidator w (getCurrentEpoch u + 2) = true ∧ w.slashed = false ∧
      w.exitEpoch = FAR_FUTURE_EPOCH := by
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
  obtain ⟨oldEpoch, old, oldEpochOk, oldOk, unexited⟩ :=
    computeCoreIndicesFrom_entrant_unexited coreOk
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
  -- The core read is the set of the epoch before the written one.
  have oldEq := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp oldEpochOk)).2
  simp only [UInt64.toNat_one] at oldEq
  have oldIs : oldEpoch = getCurrentEpoch u + 1 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega)
  subst oldIs
  have readSet : updateRead pq u = old.core.data.toList.toFinset := heldCore_of_ok oldOk
  -- A written member outside the core read is not a retained member, so it is an entrant.
  have listed := List.mem_toFinset.mp inCore
  obtain ⟨w, read, far⟩ := (unexited v listed).resolve_left fun retained =>
    outside (readSet ▸ List.mem_toFinset.mpr retained)
  rcases coreInside v listed with candidate |
    ⟨previousEpoch, previous, -, previousEpochOk, previousOk, inPrevious, -, -⟩
  · obtain ⟨w', read', active, clean⟩ := (getAttestingCandidates_spec candidatesOk).2 v candidate
    obtain rfl := Option.some.inj (read.symm.trans read')
    exact ⟨w, read, active, clean, far⟩
  · obtain rfl := Except.ok.inj (oldEpochOk.symm.trans previousEpochOk)
    obtain rfl := Except.ok.inj (oldOk.symm.trans previousOk)
    exact absurd (readSet ▸ List.mem_toFinset.mpr inPrevious) outside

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
