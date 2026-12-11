module

public import EthLib.Consensus.Proofs.DirectSafety.CoreDrift

/-!
# Proofs: the core entry of a window up to a horizon

From PQ the direct-safety drift reads the core (r1015 §4c).

`CoreDrift` bounds what each update removes from the source's voters, with the budget it carries.

This file is its twin for what enters the core.

An entrant is admitted only within the update's budget, and the budget it leaves opens the next.

The budget is the opening `core_entry_balance`, the core entry churn and the stake that left.

That stake left the candidates (613c2731b).

So a refill of a seat freed by a slashing is charged to that stake.

During a leak with a retained core nothing enters, and the budget gains at most what left.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {epoch : Epoch}

/-- Admission steps add to their starting core at most the balance they admit. -/
theorem AdmitSteps.entered_le {state : BeaconState preset fork}
    {core reached : List ValidatorIndex} {budget remaining : Gwei}
    {entered : List (ValidatorIndex × Gwei)}
    (steps : AdmitSteps config state epoch core budget entered reached remaining) :
    stake (effectiveBalanceNat state) (reached.toFinset.filter (· ∉ core)) ≤
      coreBalanceSum entered := by
  induction steps with
  | nil core budget =>
    have : core.toFinset.filter (· ∉ core) = ∅ :=
      Finset.filter_false_of_mem fun v member => by simpa using List.mem_toFinset.mp member
    simp [this, stake]
  | @cons core next reached budget remaining balance index rest _ balanceOk _ entered _ ih =>
    -- A new member of the reached core is new since `next`, or it is the one admitted now.
    have split : reached.toFinset.filter (· ∉ core) ⊆
        reached.toFinset.filter (· ∉ next) ∪ {index} := by
      intro v member
      obtain ⟨inReached, notCore⟩ := Finset.mem_filter.mp member
      by_cases inNext : v ∈ next
      · rcases enterCore_eq entered with ⟨-, rfl⟩ | ⟨-, lowest, -, rfl⟩
        · rcases List.mem_insert_iff.mp inNext with rfl | old
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact absurd old notCore
        · rcases List.mem_insert_iff.mp inNext with rfl | old
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact absurd (List.mem_of_mem_erase old) notCore
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inReached, inNext⟩)
    have weight : effectiveBalanceNat state index = balance.toNat := by
      simp [effectiveBalanceNat, balanceOk]
    calc stake (effectiveBalanceNat state) (reached.toFinset.filter (· ∉ core))
        ≤ stake (effectiveBalanceNat state) (reached.toFinset.filter (· ∉ next) ∪ {index}) :=
          Finset.sum_le_sum_of_subset split
      _ ≤ stake (effectiveBalanceNat state) (reached.toFinset.filter (· ∉ next)) +
            stake (effectiveBalanceNat state) {index} := by
          unfold stake
          rw [← Finset.sum_union_inter]
          exact Nat.le_add_right _ _
      _ ≤ coreBalanceSum rest + balance.toNat := by
          refine Nat.add_le_add ih ?_
          simp [stake, weight]
      _ = coreBalanceSum ((index, balance) :: rest) := by
          simp [coreBalanceSum, Nat.add_comm]

/-- The entry loop adds to its starting core at most its budget, less what it keeps. -/
theorem admitEntrants_entered_le {state : BeaconState preset fork}
    {core entrants core' : List ValidatorIndex} {budget kept : Gwei}
    (computed : admitEntrants config state epoch core entrants budget = .ok (core', kept)) :
    stake (effectiveBalanceNat state) (core'.toFinset.filter (· ∉ core)) + kept.toNat ≤
      budget.toNat := by
  obtain ⟨entered, remaining, -, steps, stop⟩ := admitEntrants_budget computed
  have spent := steps.budget_eq
  have added := steps.entered_le
  unfold coreBalanceSum at added
  rcases stop with ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩
  · simp only [show (0 : Gwei).toNat = 0 from rfl]
    omega
  · simp only [show (0 : Gwei).toNat = 0 from rfl]
    omega
  · omega

/-- One `update_core` adds to the previous core at most its budget, less what it keeps.

The budget is the opening `core_entry_balance`, the churn and the stake that left the candidates.

During a leak with a nonempty retained core nothing enters.

The kept balance then gains at most what left. -/
theorem updateCore_entered {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {previousEpoch : Epoch} {previousSet : AttestingSet preset}
    {candidates core : List ValidatorIndex}
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : updateCore config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimit config state = .ok limit →
      limit.toNat ≤ churn) :
    stake (effectiveBalanceNat state)
        (core.toFinset.filter (· ∉ previousSet.core.data.toList)) +
        (after.coreEntryBalance pq).toNat ≤
      (state.coreEntryBalance pq).toNat + churn +
        stake (effectiveBalanceNat state)
          (previousSet.core.data.toList.toFinset.filter
            (leftCandidates state epoch · = true)) := by
  obtain ⟨previousEpoch', previousSet', left, previousEpochOk', previousOk', names, valued,
    cases⟩ := updateCore_budget computed
  obtain rfl : previousEpoch' = previousEpoch :=
    Except.ok.inj (previousEpochOk'.symm.trans previousEpochOk)
  obtain rfl : previousSet' = previousSet := Except.ok.inj (previousOk'.symm.trans previousOk)
  set kept := (previousSet'.core.data.toList.filter (candidates.contains ·)).eraseDups
  have keptInside : ∀ v ∈ kept, v ∈ previousSet'.core.data.toList := fun v member =>
    (List.mem_filter.mp (List.mem_eraseDups.mp member)).1
  -- A validator outside the candidates left them.
  have leftOf : ∀ v, v ∉ candidates → leftCandidates state epoch v = true := by
    intro v outside
    unfold leftCandidates
    split
    · rename_i validator read
      cases active : isActiveValidator validator epoch <;>
        cases slashed : validator.slashed <;> simp only [Bool.not_false, Bool.not_true,
          Bool.true_or, Bool.false_or, Bool.or_true]
      exact absurd (mem_getAttestingCandidates candidatesOk read active slashed) outside
    · rfl
  -- The balance that left is the stake of the previous core that left the candidates.
  have leftLe : coreBalanceSum left ≤ stake (effectiveBalanceNat state)
      (previousSet'.core.data.toList.toFinset.filter (leftCandidates state epoch · = true)) := by
    unfold coreBalanceSum stake
    have values : left.map (·.2.toNat) = (left.map (·.1)).map (effectiveBalanceNat state) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p member
      simp [effectiveBalanceNat, valued p member]
    rw [values, names]
    have nodup := nodup_eraseDups (previousSet'.core.data.toList.filter (!kept.contains ·))
    rw [← List.sum_toFinset _ nodup]
    apply Finset.sum_le_sum_of_subset
    intro v member
    obtain ⟨inPrevious, notKept⟩ := List.mem_filter.mp
      (List.mem_eraseDups.mp (List.mem_toFinset.mp member))
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inPrevious, leftOf v fun candidate => ?_⟩
    have stays : v ∈ kept :=
      List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨inPrevious, by simpa using candidate⟩)
    have found : kept.contains v = true := List.elem_iff.mpr stays
    simp only [Bool.not_eq_true'] at notKept
    rw [found] at notKept
    cases notKept
  rcases cases with ⟨-, rfl, leakEq⟩ | ⟨-, churn', budget, entrants, admitted, churnOk', budgetEq,
      -, admittedOk, rfl⟩
  · -- During a leak the core is the kept core, so nothing new enters.
    have none : (kept.mergeSort).toFinset.filter (· ∉ previousSet'.core.data.toList) = ∅ :=
      Finset.filter_false_of_mem fun v member => by
        simpa using keptInside v ((List.mergeSort_perm _ _).mem_iff.mp
          (List.mem_toFinset.mp member))
    rw [none, leakEq]
    have := Nat.min_le_left ((state.coreEntryBalance pq).toNat + coreBalanceSum left)
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat
    simp only [stake, Finset.sum_empty, Nat.zero_add] at leftLe ⊢
    omega
  · have churnBound := churnLe churn' churnOk'
    have entered := admitEntrants_entered_le admittedOk
    -- A member new to the previous core is new to the kept core, which it contains.
    have sub : (admitted.mergeSort).toFinset.filter (· ∉ previousSet'.core.data.toList) ⊆
        admitted.toFinset.filter (· ∉ kept) := by
      intro v member
      obtain ⟨inCore, notPrevious⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((List.mergeSort_perm _ _).mem_iff.mp
        (List.mem_toFinset.mp inCore)), fun inKept => notPrevious (keptInside v inKept)⟩
    have new := Finset.sum_le_sum_of_subset (f := effectiveBalanceNat state) sub
    unfold stake at entered leftLe ⊢
    omega

end EthLib.Consensus

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- The attesting-set update at epoch `E` writes the core of `E + 2` against the core of `E + 1`.

What enters, together with the balance kept, fits the update's opening, churn and departed stake.

The update keeps the registry. -/
theorem processAttestingSetUpdate_entered {config : Config}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) {update after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config update pq = .ok after)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimit config update = .ok limit →
      limit.toNat ≤ churn) :
    ∃ (previousEpoch epoch : Epoch) (previous written : AttestingSet preset),
      previousEpoch.toNat = (getCurrentEpoch update).toNat + 1 ∧
      epoch.toNat = (getCurrentEpoch update).toNat + 2 ∧
      getAttestingSet update pq previousEpoch = .ok previous ∧
      getAttestingSet after pq epoch = .ok written ∧
      stake (effectiveBalanceNat update)
          (written.core.data.toList.toFinset.filter (· ∉ previous.core.data.toList)) +
          (after.coreEntryBalance pq).toNat ≤
        (update.coreEntryBalance pq).toNat + churn +
          stake (effectiveBalanceNat update)
            (previous.core.data.toList.toFinset.filter
              (leftCandidates update epoch · = true)) := by
  unfold processAttestingSetUpdate at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := updateCore_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk coreInside
  obtain ⟨previousEpoch, previous, -, previousEpochOk, previousOk, -⟩ := updateCore_budget coreOk
  -- The epoch written is the current one plus two, and the one read is one before it.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have previousEq := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp previousEpochOk)).2
  simp only [UInt64.toNat_one] at previousEq
  -- The written set holds the new core.
  have coreEq : written.core.data.toList = core := by
    unfold computeAttestingSet at writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedCore, storedOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
    subst writtenOk
    exact toAttestingSetIndices_ok storedOk
  have read : getAttestingSet { { update with coreEntryBalance := fun _ => kept } with
      attestingSets := fun _ => ring } pq epoch = .ok written := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  refine ⟨previousEpoch, epoch, previous, written, by omega, by omega, previousOk, read, ?_⟩
  rw [coreEq]
  exact updateCore_entered candidatesOk coreOk previousEpochOk previousOk churnLe

/-- One update up to the horizon adds to the core at most its budget, and carries the rest.

The bound keeps the entry budget it opens with and the one it leaves, as `removed_carry_le`.

Its share is that opening, its churn and its departed stake. -/
theorem UpdateInputUpTo.entered_carry_le {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (pq : .pq ≤ fork)
    {source update : BeaconState preset fork} {high : ℕ}
    (input : UpdateInputUpTo config checks source update high)
    {churn : ℕ} {departed : ℕ → ℕ}
    (churns : RunCoreChurnUpTo config checks source high churn)
    (departs : RunCoreDepartedUpTo config checks source high departed) :
    ∃ (after : BeaconState preset fork) (previous written : AttestingSet preset),
      EpochStage.action config checks .attestingSetUpdate update = .ok after ∧
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous ∧
      getAttestingSet after pq (getCurrentEpoch update + 2) = .ok written ∧
      stake (effectiveBalanceNat update)
          (written.core.data.toList.toFinset.filter (· ∉ previous.core.data.toList)) +
          (after.coreEntryBalance pq).toNat ≤
        (update.coreEntryBalance pq).toNat + churn + departed (getCurrentEpoch update).toNat := by
  have kept := input
  obtain ⟨-, -, next, -, -, -, -, actionOk⟩ := kept
  have edge := EpochStage.action_cases.mp actionOk
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  obtain ⟨previousEpoch, epoch, previous, written, previousNat, epochNat, previousOk, writtenOk,
    entered⟩ := processAttestingSetUpdate_entered lookahead edge (churns update input)
  have fits : (getCurrentEpoch update).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  -- The epochs it reads and writes are the current one plus one and plus two.
  have previousEq : previousEpoch = getCurrentEpoch update + 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_one, previousNat, Nat.mod_eq_of_lt (by omega)]
  have epochEq : epoch = getCurrentEpoch update + 2 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, epochNat, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  subst previousEq epochEq
  refine ⟨next, previous, written, actionOk, previousOk, writtenOk, ?_⟩
  have gone := departs update input pq previous previousOk
  omega

end EthLib.Consensus.Models.Network
