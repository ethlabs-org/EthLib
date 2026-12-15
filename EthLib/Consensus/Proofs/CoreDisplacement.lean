module

public import EthLib.Consensus.Proofs.CoreRank
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the core stake that the entry loop displaces

From PQ the entry loop of `update_core` (`admitEntrants`) admits entrants one by one.

An entrant into a full core replaces the core validator with the lowest effective balance.

That validator weighs at most the entrant, and every entrant is charged to the entry budget.

So the loop removes from the starting core at most what it admits (`AdmitSteps.displaced_le`).

It therefore removes at most the budget.

This is the core half of the ruled near-window bound.

A core voter that a later set omits was displaced within the budget, or left the candidates.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config}
variable {epoch : Epoch}

/-- The seeded tie can replace a validator of equal balance, but never a heavier one. -/
private theorem lowest_le_of_canEnterCore {state : BeaconState preset fork}
    {core : List ValidatorIndex} {index lowest : ValidatorIndex} {balance : Gwei}
    (full : config.CORE_SIZE.toNat ≤ core.length)
    (admitted : canEnterCore config state epoch core index = .ok true)
    (lowestOk : getLowestBalanceCoreValidator state epoch core = .ok lowest)
    (balanceOk : effectiveBalanceAt state index = .ok balance) :
    effectiveBalanceNat state lowest ≤ balance.toNat := by
  unfold canEnterCore at admitted
  simp only [Nat.not_lt.mpr full, ↓reduceIte, lowestOk, bind_ok_iff] at admitted
  obtain ⟨chosen, same, a, ra, b, rb, before⟩ := admitted
  obtain rfl : lowest = chosen := Except.ok.inj same
  have ha := rank_deficit ra
  have hb := rank_deficit rb
  simp only [effectiveBalanceNat, balanceOk] at ha
  have le : a.1.toNat ≤ b.1.toNat := by
    simp [coreRankBefore, pure, Except.pure] at before
    rcases before with lt | ⟨eq, -⟩
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt)
    · rw [eq]
  omega

/-- Admission steps remove from a set of starting core validators at most the balance they admit.

Each step removes at most the lowest-balance validator of a full core.

That validator weighs at most the entrant that takes its seat. -/
theorem AdmitSteps.displaced_le {state : BeaconState preset fork}
    {core reached : List ValidatorIndex} {budget remaining : Gwei}
    {entered : List (ValidatorIndex × Gwei)}
    (steps : AdmitSteps config state epoch core budget entered reached remaining) :
    ∀ S : Finset ValidatorIndex, (∀ v ∈ S, v ∈ core) →
      stake (effectiveBalanceNat state) (S.filter (· ∉ reached)) ≤ coreBalanceSum entered := by
  induction steps with
  | nil core budget =>
    intro S inside
    have : S.filter (· ∉ core) = ∅ := Finset.filter_false_of_mem fun v member => by
      simpa using inside v member
    simp [this, stake]
  | @cons core next reached budget remaining balance index rest admitted balanceOk _ entered _ ih =>
    intro S inside
    -- The validators of `S` that stay in the core after this step.
    have staying := ih (S.filter (· ∈ next)) fun v member => (Finset.mem_filter.mp member).2
    -- At most one validator of `S` leaves at this step, and only from a full core.
    have split : S.filter (· ∉ reached) ⊆
        (S.filter (· ∈ next)).filter (· ∉ reached) ∪ S.filter (· ∉ next) := by
      intro v member
      obtain ⟨inS, gone⟩ := Finset.mem_filter.mp member
      by_cases kept : v ∈ next
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inS, kept⟩,
          gone⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inS, kept⟩)
    have left : stake (effectiveBalanceNat state) (S.filter (· ∉ next)) ≤ balance.toNat := by
      rcases enterCore_eq entered with ⟨-, rfl⟩ | ⟨full, lowest, lowestOk, rfl⟩
      · -- A free seat removes nobody.
        have : S.filter (· ∉ core.insert index) = ∅ := Finset.filter_false_of_mem fun v m => by
          simp only [Decidable.not_not]
          exact List.mem_insert_iff.mpr (.inr (inside v m))
        rw [this]
        simp [stake]
      · -- A full core removes at most the lowest-balance validator.
        have sub : S.filter (· ∉ (core.erase lowest).insert index) ⊆ {lowest} := by
          intro v member
          obtain ⟨inS, gone⟩ := Finset.mem_filter.mp member
          by_contra other
          apply gone
          exact List.mem_insert_iff.mpr (.inr ((List.mem_erase_of_ne (by simpa using other)).mpr
            (inside v inS)))
        refine Nat.le_trans (Finset.sum_le_sum_of_subset sub) ?_
        simp only [Finset.sum_singleton]
        exact lowest_le_of_canEnterCore full admitted lowestOk balanceOk
    calc stake (effectiveBalanceNat state) (S.filter (· ∉ reached))
        ≤ stake (effectiveBalanceNat state)
            ((S.filter (· ∈ next)).filter (· ∉ reached) ∪ S.filter (· ∉ next)) :=
          Finset.sum_le_sum_of_subset split
      _ ≤ stake (effectiveBalanceNat state) ((S.filter (· ∈ next)).filter (· ∉ reached)) +
            stake (effectiveBalanceNat state) (S.filter (· ∉ next)) :=
          by
            unfold stake
            rw [← Finset.sum_union_inter]
            exact Nat.le_add_right _ _
      _ ≤ coreBalanceSum rest + balance.toNat := Nat.add_le_add staying left
      _ = coreBalanceSum ((index, balance) :: rest) := by
          simp [coreBalanceSum, Nat.add_comm]

/-- The entry loop removes from its starting core at most its budget, less what it keeps. -/
theorem admitEntrants_displaced_le {state : BeaconState preset fork}
    {core entrants core' : List ValidatorIndex} {budget kept : Gwei}
    (computed : admitEntrants config state epoch core entrants budget = .ok (core', kept))
    (S : Finset ValidatorIndex) (inside : ∀ v ∈ S, v ∈ core) :
    stake (effectiveBalanceNat state) (S.filter (· ∉ core')) + kept.toNat ≤ budget.toNat := by
  obtain ⟨entered, remaining, -, steps, stop⟩ := admitEntrants_budget computed
  have spent := steps.budget_eq
  have displaced := steps.displaced_le S inside
  unfold coreBalanceSum at displaced
  rcases stop with ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩
  · simp only [show (0 : Gwei).toNat = 0 from rfl]
    omega
  · simp only [show (0 : Gwei).toNat = 0 from rfl]
    omega
  · omega

/-- A validator of the previous core that is still a candidate stays in the kept core. -/
private theorem mem_kept {previous candidates : List ValidatorIndex} {v : ValidatorIndex}
    (inPrevious : v ∈ previous) (candidate : v ∈ candidates) :
    v ∈ (previous.filter (candidates.contains ·)).eraseDups :=
  List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨inPrevious, by simpa using candidate⟩)

/-- One `update_core` removes from its core at most what left the candidates, plus its budget.

The budget is the opening `core_entry_balance`, the core entry churn and what left.

The balance that the update keeps for the next one counts against the budget too.

So the budgets of successive updates add up.

The churn is any bound on the churn limit that the update reads.

During a leak with a nonempty retained core, only validators that left the candidates leave it.

The kept balance then gains at most what left. -/
theorem updateCore_removed {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch previousEpoch : Epoch} {previousSet : AttestingSet preset}
    {candidates core : List ValidatorIndex}
    (computed : updateCore config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    (S : Finset ValidatorIndex) (inside : ∀ v ∈ S, v ∈ previousSet.core.data.toList)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimitBeforeDrift config state = .ok limit →
      limit.toNat ≤ churn) :
    stake (effectiveBalanceNat state) (S.filter (· ∉ core)) + (after.coreEntryBalance pq).toNat ≤
      stake (effectiveBalanceNat state) (S.filter (· ∉ candidates)) +
        ((state.coreEntryBalance pq).toNat + churn +
          stake (effectiveBalanceNat state)
            (previousSet.core.data.toList.toFinset.filter (· ∉ candidates))) := by
  obtain ⟨previousEpoch', previousSet', left, previousEpochOk', previousOk', names, valued,
    cases⟩ := updateCore_budget computed
  obtain rfl : previousEpoch' = previousEpoch :=
    Except.ok.inj (previousEpochOk'.symm.trans previousEpochOk)
  obtain rfl : previousSet' = previousSet := Except.ok.inj (previousOk'.symm.trans previousOk)
  set kept := (previousSet'.core.data.toList.filter (candidates.contains ·)).eraseDups
  -- A validator of `S` that leaves the core left the candidates, or the entry loop removed it.
  have split : ∀ admitted : List ValidatorIndex, core = admitted.mergeSort →
      S.filter (· ∉ core) ⊆ S.filter (· ∉ candidates) ∪
        (S.filter (· ∈ kept)).filter (· ∉ admitted) := by
    intro admitted rfl v member
    obtain ⟨inS, gone⟩ := Finset.mem_filter.mp member
    have gone' : v ∉ admitted := fun m => gone ((List.mergeSort_perm _ _).mem_iff.mpr m)
    by_cases candidate : v ∈ candidates
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨inS, mem_kept (inside v inS) candidate⟩, gone'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inS, candidate⟩)
  have union : ∀ A B : Finset ValidatorIndex, stake (effectiveBalanceNat state) (A ∪ B) ≤
      stake (effectiveBalanceNat state) A + stake (effectiveBalanceNat state) B := by
    intro A B
    unfold stake
    rw [← Finset.sum_union_inter]
    exact Nat.le_add_right _ _
  -- The balance that left is the stake of the previous core outside the candidates.
  have leftEq : coreBalanceSum left ≤ stake (effectiveBalanceNat state)
      (previousSet'.core.data.toList.toFinset.filter (· ∉ candidates)) := by
    unfold coreBalanceSum stake
    have values : left.map (·.2.toNat) = (left.map (·.1)).map (effectiveBalanceNat state) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p member
      simp [effectiveBalanceNat, valued p member]
    rw [values, names]
    have nodup := nodup_eraseDups (previousSet'.core.data.toList.filter
      (!kept.contains ·))
    rw [← List.sum_toFinset _ nodup]
    apply Finset.sum_le_sum_of_subset
    intro v member
    obtain ⟨inPrevious, notKept⟩ := List.mem_filter.mp
      (List.mem_eraseDups.mp (List.mem_toFinset.mp member))
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inPrevious, fun candidate => ?_⟩
    have stays := mem_kept inPrevious candidate
    simp only [Bool.not_eq_true'] at notKept
    have found : kept.contains v = true := List.elem_iff.mpr stays
    rw [found] at notKept
    cases notKept
  rcases cases with ⟨-, rfl, leakEq⟩ | ⟨-, churn', budget, entrants, admitted, churnOk', budgetEq,
      -, admittedOk, rfl⟩
  · -- During a leak the core is the kept core, and only those that left the candidates go.
    have sub : S.filter (· ∉ kept.mergeSort) ⊆ S.filter (· ∉ candidates) := by
      intro v member
      obtain ⟨inS, gone⟩ := Finset.mem_filter.mp member
      refine Finset.mem_filter.mpr ⟨inS, fun candidate => gone ?_⟩
      exact (List.mergeSort_perm _ _).mem_iff.mpr (mem_kept (inside v inS) candidate)
    -- The budget gains at most what left.
    have removed := Finset.sum_le_sum_of_subset (f := effectiveBalanceNat state) sub
    unfold stake at leftEq ⊢
    omega
  · have churnBound := churnLe churn' churnOk'
    have displaced := admitEntrants_displaced_le admittedOk (S.filter (· ∈ kept))
      fun v member => (Finset.mem_filter.mp member).2
    have step : stake (effectiveBalanceNat state) (S.filter (· ∉ admitted.mergeSort)) ≤
        stake (effectiveBalanceNat state) (S.filter (· ∉ candidates)) +
          stake (effectiveBalanceNat state) ((S.filter (· ∈ kept)).filter (· ∉ admitted)) :=
      (Finset.sum_le_sum_of_subset (split admitted rfl)).trans (union _ _)
    omega

/-- A validator that cannot be a candidate at the epoch: its entry is slashed or not active then.

A missing entry counts too, and weighs nothing. -/
def leftCandidates (state : BeaconState preset fork) (epoch : Epoch) (index : ValidatorIndex) :
    Bool :=
  match state.validators.data[index.toNat]? with
  | some validator => !isActiveValidator validator epoch || validator.slashed
  | none => true

/-- What leaves the core in one `update_core` left the candidates, or its budget pays for it.

The balance that the update keeps comes off that budget. -/
theorem updateCore_removed_left {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch previousEpoch : Epoch} {previousSet : AttestingSet preset}
    {candidates core : List ValidatorIndex}
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : updateCore config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    (S : Finset ValidatorIndex) (inside : ∀ v ∈ S, v ∈ previousSet.core.data.toList)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimitBeforeDrift config state = .ok limit →
      limit.toNat ≤ churn) :
    stake (effectiveBalanceNat state) (S.filter (· ∉ core)) + (after.coreEntryBalance pq).toNat ≤
      stake (effectiveBalanceNat state) (S.filter (leftCandidates state epoch · = true)) +
        ((state.coreEntryBalance pq).toNat + churn +
          stake (effectiveBalanceNat state)
            (previousSet.core.data.toList.toFinset.filter
              (leftCandidates state epoch · = true))) := by
  have left : ∀ v, v ∉ candidates → leftCandidates state epoch v = true := by
    intro v outside
    unfold leftCandidates
    split
    · rename_i validator read
      cases active : isActiveValidator validator epoch <;>
        cases slashed : validator.slashed <;> simp only [Bool.not_false, Bool.not_true,
          Bool.true_or, Bool.false_or, Bool.or_true]
      exact absurd (mem_getAttestingCandidates candidatesOk read active slashed) outside
    · rfl
  have widen : ∀ T : Finset ValidatorIndex, stake (effectiveBalanceNat state)
      (T.filter (· ∉ candidates)) ≤
        stake (effectiveBalanceNat state) (T.filter (leftCandidates state epoch · = true)) := by
    intro T
    apply Finset.sum_le_sum_of_subset
    intro v member
    obtain ⟨inT, outside⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨inT, left v outside⟩
  have removed := updateCore_removed computed previousEpochOk previousOk S inside churnLe
  have := widen S
  have := widen previousSet.core.data.toList.toFinset
  omega

/-- The leave law and the spend of one `compute_core_indices_and_update_churn` (pq-orbit
5f07d0fe8).

A validator of the previous core leaves the core only when it is no longer active at the epoch
(it reached its exit epoch, or is outside the registry), or when the walk displaced it.

Each validator of the core was in the previous core or is an entrant admitted, which is a
candidate.

The update spends what it charges: the effective balance of each entrant admitted, plus twice the
effective balance of each validator displaced, plus the carry it keeps, is at most the carry it
read plus the core entry churn.

```text
sum EB(admitted) + 2 * sum EB(displaced) + kept ≤ carry + churn
```

During a leak with a nonempty core nothing enters, no one is displaced, and the carry is
unchanged. -/
theorem computeCoreIndicesFrom_leaves {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset)
      (displaced admitted : List ValidatorIndex),
      liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      (∀ v ∈ previousSet.core.data.toList, v ∉ core → v ∈ displaced ∨
        ¬ ∃ validator, state.validators.data[v.toNat]? = some validator ∧
          isActiveValidator validator epoch = true) ∧
      (∀ v ∈ displaced, v ∈ previousSet.core.data.toList ∧ v ∉ core) ∧
      displaced.Nodup ∧
      (∀ v ∈ admitted, v ∈ candidates) ∧
      (∀ v ∈ core, v ∈ admitted ∨ v ∈ previousSet.core.data.toList) ∧
      ((displaced = [] ∧ admitted = [] ∧ after = state) ∨
        ∃ churn, getCoreEntryChurnLimit config state = .ok churn ∧
          (admitted.map (effectiveBalanceNat state)).sum +
              2 * (displaced.map (effectiveBalanceNat state)).sum +
              (after.coreEntryBalance pq).toNat ≤
            (state.coreEntryBalance pq).toNat + churn.toNat) := by
  obtain ⟨previousEpoch, previousSet, active, previousEpochOk, previousOk, activeSub, activeMem,
    cases⟩ := computeCoreIndicesFrom_cases computed
  have stayed : ∀ v ∈ previousSet.core.data.toList, (∃ validator,
      state.validators.data[v.toNat]? = some validator ∧ isActiveValidator validator epoch = true) →
      v ∈ active.eraseDups := fun v inPrevious isActive =>
    List.mem_eraseDups.mpr ((activeMem v).mpr ⟨inPrevious, isActive⟩)
  rcases cases with ⟨-, -, rfl, rfl⟩ |
    ⟨churn, budget, entrants, staying, staying', displaced, admitted, left, churnOk, budgetNat,
      entrantsIn, -, -, stayingPerm, -, prefixOk, stayingEq, -, spent, -, rfl, corePerm⟩
  · -- During a leak only the validators that are no longer active leave.
    refine ⟨previousEpoch, previousSet, [], [], previousEpochOk, previousOk,
      fun v inPrevious gone => .inr fun isActive => gone ?_, by simp, List.nodup_nil, by simp,
      fun v member => .inr (List.mem_filter.mp member).1, .inl ⟨rfl, rfl, rfl⟩⟩
    exact List.mem_filter.mpr ⟨inPrevious, by simpa using stayed v inPrevious isActive⟩
  have stayingNodup : staying.Nodup := stayingPerm.nodup_iff.mpr (nodup_eraseDups _)
  have inStaying : ∀ v ∈ displaced, v ∈ staying := fun v member =>
    stayingEq ▸ List.mem_append_right _ member
  have apart : ∀ v ∈ displaced, v ∉ staying' := fun v member inFront =>
    (List.nodup_append.mp (stayingEq ▸ stayingNodup)).2.2 v inFront v member rfl
  have fromActive : ∀ v ∈ staying, v ∈ active := fun v member =>
    List.mem_eraseDups.mp (stayingPerm.mem_iff.mp member)
  refine ⟨previousEpoch, previousSet, displaced, admitted, previousEpochOk, previousOk,
    fun v inPrevious gone => ?_, fun v member => ⟨activeSub.subset (fromActive v
      (inStaying v member)), fun inCore => ?_⟩,
    (stayingEq ▸ stayingNodup).sublist (List.sublist_append_right _ _),
    fun v member => (entrantsIn v (prefixOk.subset member)).1, fun v member => ?_,
    .inr ⟨churn, churnOk, ?_⟩⟩
  · -- A validator still active is among those staying, so the walk displaced it.
    by_cases isActive : ∃ validator, state.validators.data[v.toNat]? = some validator ∧
        isActiveValidator validator epoch = true
    · have member : v ∈ staying := stayingPerm.mem_iff.mpr (stayed v inPrevious isActive)
      rw [stayingEq] at member
      rcases List.mem_append.mp member with front | popped
      · exact absurd (corePerm.mem_iff.mpr (List.mem_append_left _ front)) gone
      · exact .inl popped
    · exact .inr isActive
  · -- A displaced validator is neither among those staying nor an entrant.
    rcases List.mem_append.mp (corePerm.mem_iff.mp inCore) with front | entered
    · exact apart v member front
    · exact (entrantsIn v (prefixOk.subset entered)).2.1 (fromActive v (inStaying v member))
  · rcases List.mem_append.mp (corePerm.mem_iff.mp member) with front | entered
    · exact .inr (activeSub.subset (fromActive v (stayingEq ▸ List.mem_append_left _ front)))
    · exact .inl entered
  · dsimp only
    split
    · omega
    · rw [UInt64.toNat_zero]
      omega

/-- The walk displaces only validators outside a set `T` of at most the free seats.

`T` holds the entrants still to walk, and the staying validators that it holds come first among
them.
When those staying in `T`, the entrants admitted and those still to walk fit `CORE_SIZE`, an
entrant displaces only when some staying validator is outside `T`, and the last one is. -/
theorem walkCoreEntrants_displaced_outside {state : BeaconState preset fork}
    (T : List ValidatorIndex) :
    ∀ {staying admitted entrants : List ValidatorIndex} {budget : Gwei}
      {staying' admitted' : List ValidatorIndex} {left : Gwei},
      walkCoreEntrants config state staying admitted entrants budget =
        .ok (staying', admitted', left) →
      staying.Pairwise (fun a b => b ∈ T → a ∈ T) →
      staying.countP (fun x => decide (x ∈ T)) + admitted.length + entrants.length ≤
        config.CORE_SIZE.toNat →
      ∀ d ∈ staying, d ∉ staying' → d ∉ T
  | staying, admitted, [], budget, staying', admitted', left, computed, _, _ => by
    simp only [walkCoreEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl, rfl⟩ := computed
    intro d member gone
    exact absurd member gone
  | staying, admitted, index :: rest, budget, staying', admitted', left, computed, topFirst,
      fits => by
    unfold walkCoreEntrants at computed
    obtain ⟨balance, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨cost, costOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨-, displacing⟩ := coreEntrantCost_ok costOk
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl, rfl⟩ := computed
      intro d member gone
      exact absurd member gone
    simp only [List.length_cons] at fits
    cases displaces : decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length)
    · simp only [displaces, Bool.false_eq_true, ↓reduceIte] at computed
      have fits' : staying.countP (fun x => decide (x ∈ T)) + (admitted ++ [index]).length +
          rest.length ≤ config.CORE_SIZE.toNat := by
        simp only [List.length_append, List.length_singleton]
        omega
      exact walkCoreEntrants_displaced_outside T computed topFirst fits'
    · obtain ⟨front, lowest, rfl, -⟩ := displacing displaces
      simp only [displaces, ↓reduceIte, List.dropLast_concat] at computed
      have full : config.CORE_SIZE.toNat ≤ (front ++ [lowest]).length + admitted.length := by
        simpa using displaces
      -- Some staying validator is outside `T`, so the last one is.
      have lowestOut : lowest ∉ T := by
        intro inT
        have all : ∀ x ∈ front ++ [lowest], decide (x ∈ T) = true := by
          intro x member
          rcases List.mem_append.mp member with early | last
          · exact decide_eq_true ((List.pairwise_append.mp topFirst).2.2 x early lowest
              List.mem_cons_self inT)
          · rw [List.mem_singleton.mp last]
            exact decide_eq_true inT
        rw [List.countP_eq_length.mpr all] at fits
        omega
      have countEq : (front ++ [lowest]).countP (fun x => decide (x ∈ T)) =
          front.countP (fun x => decide (x ∈ T)) := by
        simp [List.countP_append, lowestOut]
      intro d member gone
      rcases List.mem_append.mp member with early | last
      · have fits' : front.countP (fun x => decide (x ∈ T)) + (admitted ++ [index]).length +
            rest.length ≤ config.CORE_SIZE.toNat := by
          rw [countEq] at fits
          simp only [List.length_append, List.length_singleton]
          omega
        exact walkCoreEntrants_displaced_outside T computed
          (List.pairwise_append.mp topFirst).1 fits' d early gone
      · rw [List.mem_singleton.mp last]
        exact lowestOut

/-- **The rank cut of `compute_core_indices_and_update_churn` (pq-orbit 5f07d0fe8).**

A validator of the previous core that is still active at the epoch and leaves the core was
displaced, and an entrant admitted in the same update, outside the previous core, weighs at least
as much.

The displaced validator is outside the target, the first `CORE_SIZE` of the sorted eligible
validators, and every entrant is in it, so the entrant ranks before it.
The rank compares the balance deficit first. -/
theorem computeCoreIndicesFrom_cut {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch previousEpoch : Epoch} {previousSet : AttestingSet preset}
    {candidates core : List ValidatorIndex}
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    {v : ValidatorIndex} (inPrevious : v ∈ previousSet.core.data.toList) (gone : v ∉ core)
    (isActive : ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator epoch = true) :
    ∃ e ∈ core, e ∉ previousSet.core.data.toList ∧
      effectiveBalanceNat state v ≤ effectiveBalanceNat state e := by
  obtain ⟨candidatesNodup, candidateFacts⟩ := getAttestingCandidates_spec candidatesOk
  unfold computeCoreIndicesFrom at computed
  rw [previousEpochOk, ok_bind, previousOk, ok_bind] at computed
  obtain ⟨active, activeOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨-, activeMem⟩ := activeKept_spec activeOk
  have inActive : v ∈ active := (activeMem v).mpr ⟨inPrevious, isActive⟩
  set kept := active.eraseDups with keptEq
  have inKept : v ∈ kept := List.mem_eraseDups.mpr inActive
  obtain ⟨leak, -, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · -- During a leak the core keeps every previous member still active.
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨-, rfl⟩ := computed
    exact absurd (List.mem_filter.mpr ⟨inPrevious, by simpa using inKept⟩) gone
  obtain ⟨churn, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨budget, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨nonExiting, nonExitingOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨sorted, sortedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨staying, stayingOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨staying', admitted, left⟩, walkOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨-, rfl⟩ := computed
  set eligible := kept ++ nonExiting.filter (!kept.contains ·) with eligibleEq
  set target := sorted.take config.CORE_SIZE.toNat with targetEq
  set entrants := target.filter (!kept.contains ·) with entrantsEq
  have nonExitingSub := nonExiting_sublist nonExitingOk
  have eligibleNodup : eligible.Nodup := by
    refine List.nodup_append.mpr ⟨nodup_eraseDups _,
      (candidatesNodup.sublist nonExitingSub).filter _, ?_⟩
    intro a inKept' b inRest same
    subst same
    have := (List.mem_filter.mp inRest).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    simp [inKept'] at this
  have sortedPerm := sortByCoreRank_perm sortedOk
  have sortedNodup : sorted.Nodup := sortedPerm.nodup_iff.mpr eligibleNodup
  have sortedOrder := sortByCoreRank_pairwise eligibleNodup sortedOk
  have stayingPerm := sortByCoreRank_perm stayingOk
  have stayingOrder := sortByCoreRank_pairwise (nodup_eraseDups _) stayingOk
  have keptInSorted : ∀ x ∈ kept, x ∈ sorted := fun x member =>
    sortedPerm.mem_iff.mpr (List.mem_append_left _ member)
  have corePerm := sortByCoreRank_perm rankedOk
  -- The staying validators in the target come first.
  have topFirst : staying.Pairwise (fun a b => b ∈ target → a ∈ target) :=
    stayingOrder.imp_of_mem fun {a b} aMember _ before inTarget =>
      mem_take_of_rankLt sortedOrder inTarget (keptInSorted a (stayingPerm.mem_iff.mp aMember))
        before
  -- Those in the target and the entrants are apart parts of the target.
  have fits : staying.countP (fun x => decide (x ∈ target)) + ([] : List ValidatorIndex).length +
      entrants.length ≤ config.CORE_SIZE.toNat := by
    have stayingNodup : staying.Nodup := stayingPerm.nodup_iff.mpr (nodup_eraseDups _)
    have targetNodup : target.Nodup := sortedNodup.sublist (List.take_sublist _ _)
    have inStaying : staying.countP (fun x => decide (x ∈ target)) =
        (target.filter (kept.contains ·)).length := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (stayingNodup.filter _),
        ← List.toFinset_card_of_nodup (targetNodup.filter _)]
      congr 1
      ext x
      simp only [List.toFinset_filter, Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq,
        List.contains_iff_mem, stayingPerm.mem_iff]
      tauto
    rw [inStaying, List.length_nil, Nat.add_zero, entrantsEq]
    have split : target.length = (target.filter (kept.contains ·)).length +
        (target.filter (!kept.contains ·)).length :=
      List.length_eq_length_filter_add _
    have short : target.length ≤ config.CORE_SIZE.toNat := List.length_take_le _ _
    omega
  have inStaying : v ∈ staying := stayingPerm.mem_iff.mpr inKept
  have notStaying' : v ∉ staying' := fun member =>
    gone (corePerm.mem_iff.mpr (List.mem_append_left _ member))
  have outside := walkCoreEntrants_displaced_outside target walkOk topFirst fits v inStaying
    notStaying'
  -- The walk admitted at least one entrant, as it displaced `v`.
  obtain ⟨entered, displaced, prefixOk, admittedEq, stayingEq, -, -, -, pops⟩ :=
    walkCoreEntrants_spec walkOk
  simp only [List.nil_append] at admittedEq
  have inDisplaced : v ∈ displaced := by
    rw [stayingEq] at inStaying
    rcases List.mem_append.mp inStaying with front | popped
    · exact absurd front notStaying'
    · exact popped
  obtain ⟨e, inEntered⟩ : ∃ e, e ∈ entered := by
    cases entered with
    | nil =>
      cases displaced with
      | nil => exact absurd inDisplaced List.not_mem_nil
      | cons _ _ => simp at pops
    | cons e _ => exact ⟨e, List.mem_cons_self⟩
  have eEntrant := prefixOk.subset inEntered
  obtain ⟨eTarget, eOutside⟩ := List.mem_filter.mp eEntrant
  have eNotKept : e ∉ kept := by simpa using eOutside
  -- An entrant is a candidate, so it is active; outside the kept core it was not in the previous
  -- core.
  have eSorted := List.mem_of_mem_take eTarget
  have eCandidate : e ∈ candidates := by
    rcases List.mem_append.mp (sortedPerm.mem_iff.mp eSorted) with early | late
    · exact absurd early eNotKept
    · exact nonExitingSub.subset (List.mem_filter.mp late).1
  have eNotPrevious : e ∉ previousSet.core.data.toList := fun inPrevious' => by
    obtain ⟨validator, found, eActive, -⟩ := candidateFacts e eCandidate
    exact eNotKept (List.mem_eraseDups.mpr ((activeMem e).mpr ⟨inPrevious', validator, found,
      eActive⟩))
  have before := pairwise_of_mem_take sortedOrder eTarget (keptInSorted v inKept) outside
  refine ⟨e, corePerm.mem_iff.mpr (List.mem_append_right _ (admittedEq ▸ inEntered)),
    eNotPrevious, ?_⟩
  exact effectiveBalanceNat_le_of_rankLt (ranks_of_sortByCoreRank sortedOk e
    (sortedPerm.mem_iff.mp eSorted)) (ranks_of_sortByCoreRank sortedOk v
    (sortedPerm.mem_iff.mp (keptInSorted v inKept))) before

/-- What leaves the core in one `compute_core_indices_and_update_churn` left the candidates.

Or its budget pays for it: a validator still active leaves only when the walk displaces it, and
each displaced validator is charged twice its effective balance.

From pq-orbit 5f07d0fe8 this holds for a core read of any size, and the departed balance funds
nothing; the last term is no longer spent.
The size and repeat premises are not read. -/
theorem computeCoreIndicesFrom_removed_left {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} {epoch previousEpoch : Epoch} {previousSet : AttestingSet preset}
    {candidates core : List ValidatorIndex}
    (_candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    (_small : previousSet.core.data.size ≤ config.CORE_SIZE.toNat)
    (_stored : AttestingSetsNodup state) (S : Finset ValidatorIndex)
    (inside : ∀ v ∈ S, v ∈ previousSet.core.data.toList)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimit config state = .ok limit →
      limit.toNat ≤ churn) :
    stake (effectiveBalanceNat state) (S.filter (· ∉ core)) + (after.coreEntryBalance pq).toNat ≤
      stake (effectiveBalanceNat state) (S.filter (leftCandidates state epoch · = true)) +
        ((state.coreEntryBalance pq).toNat + churn +
          stake (effectiveBalanceNat state)
            (previousSet.core.data.toList.toFinset.filter
              (leftCandidates state epoch · = true))) := by
  obtain ⟨previousEpoch', previousSet', displaced, admitted, previousEpochOk', previousOk', leaves,
    -, displacedNodup, -, -, spends⟩ := computeCoreIndicesFrom_leaves computed
  obtain rfl : previousEpoch' = previousEpoch :=
    Except.ok.inj (previousEpochOk'.symm.trans previousEpochOk)
  obtain rfl : previousSet' = previousSet := Except.ok.inj (previousOk'.symm.trans previousOk)
  -- A validator that is not active at the epoch left the candidates.
  have inactive : ∀ v, (¬ ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator epoch = true) → leftCandidates state epoch v = true := by
    intro v gone
    unfold leftCandidates
    split
    · rename_i validator read
      have : isActiveValidator validator epoch = false := by
        cases active : isActiveValidator validator epoch
        · rfl
        · exact absurd ⟨validator, read, active⟩ gone
      simp [this]
    · rfl
  have covered : S.filter (· ∉ core) ⊆
      S.filter (leftCandidates state epoch · = true) ∪ displaced.toFinset := by
    intro v member
    obtain ⟨inS, gone⟩ := Finset.mem_filter.mp member
    rcases leaves v (inside v inS) gone with popped | isActive
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr popped)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inS, inactive v isActive⟩)
  have union := Finset.sum_union_inter (s₁ := S.filter (leftCandidates state epoch · = true))
    (s₂ := displaced.toFinset) (f := effectiveBalanceNat state)
  have bound := Finset.sum_le_sum_of_subset (f := effectiveBalanceNat state) covered
  have popped : stake (effectiveBalanceNat state) displaced.toFinset =
      (displaced.map (effectiveBalanceNat state)).sum := by
    unfold stake
    exact List.sum_toFinset _ displacedNodup
  -- The churn the update reads is within the bound, when it reads one.
  have spent : (displaced.map (effectiveBalanceNat state)).sum +
      (after.coreEntryBalance pq).toNat ≤ (state.coreEntryBalance pq).toNat + churn := by
    rcases spends with ⟨rfl, -, rfl⟩ | ⟨limit, churnOk, spent⟩
    · simp
    · have := churnLe limit churnOk
      omega
  unfold stake at popped ⊢
  omega

/-- A registered validator activated by the epoch that left the candidates was slashed or exited.

An exit by the epoch is assigned, so the exit reserve can charge it.

The rest of `leftCandidates` is the slashed stake. -/
theorem leftCandidates_split {state : BeaconState preset fork} {epoch : Epoch}
    {index : ValidatorIndex} {validator : Validator}
    (read : state.validators.data[index.toNat]? = some validator)
    (activated : validator.activationEpoch ≤ epoch)
    (gone : leftCandidates state epoch index = true) :
    validator.slashed = true ∨ validator.exitEpoch ≤ epoch := by
  unfold leftCandidates at gone
  rw [read] at gone
  unfold isActiveValidator at gone
  cases slashed : validator.slashed
  · right
    simp only [slashed, Bool.or_false, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at gone
    rcases gone with early | late
    · exact absurd activated early
    · exact UInt64.not_lt.mp late
  · exact Or.inl rfl

/-- Whether the registry entry of an index is slashed. -/
def slashedIn (state : BeaconState preset fork) (index : ValidatorIndex) : Bool :=
  match state.validators.data[index.toNat]? with
  | some validator => validator.slashed
  | none => false

/-- Whether the registry entry of an index has exited by the epoch. -/
def exitedBy (state : BeaconState preset fork) (epoch : Epoch) (index : ValidatorIndex) : Bool :=
  match state.validators.data[index.toNat]? with
  | some validator => decide (validator.exitEpoch ≤ epoch)
  | none => false

/-- Among validators activated by the epoch, the stake that left the candidates is bounded.

It is at most the slashed stake plus the stake that exited by the epoch. -/
theorem stake_leftCandidates_le {state : BeaconState preset fork} {epoch : Epoch}
    (S : Finset ValidatorIndex)
    (activated : ∀ v ∈ S, ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      validator.activationEpoch ≤ epoch) :
    stake (effectiveBalanceNat state) (S.filter (leftCandidates state epoch · = true)) ≤
      stake (effectiveBalanceNat state) (S.filter (slashedIn state · = true)) +
        stake (effectiveBalanceNat state) (S.filter (exitedBy state epoch · = true)) := by
  have covered : S.filter (leftCandidates state epoch · = true) ⊆
      S.filter (slashedIn state · = true) ∪ S.filter (exitedBy state epoch · = true) := by
    intro v member
    obtain ⟨inS, gone⟩ := Finset.mem_filter.mp member
    obtain ⟨validator, read, early⟩ := activated v inS
    rcases leftCandidates_split read early gone with slashed | exited
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨inS, by simp [slashedIn, read, slashed]⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨inS, by simp [exitedBy, read, exited]⟩)
  unfold stake
  refine (Finset.sum_le_sum_of_subset covered).trans ?_
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

/-- The effective-balance drift of a set between two states.

Each validator counts what it weighed in the first state above its weight in the second. -/
def balanceDrift (first : BeaconState preset fork) (second : BeaconState preset fork')
    (S : Finset ValidatorIndex) : ℕ :=
  ∑ v ∈ S, (effectiveBalanceNat first v - effectiveBalanceNat second v)

/-- The stake of a set in one state is at most its stake in another plus the drift between them.

A bound charged at an update's state carries to the source's weights at this cost. -/
theorem stake_le_add_drift (first : BeaconState preset fork) (second : BeaconState preset fork')
    (S : Finset ValidatorIndex) :
    stake (effectiveBalanceNat first) S ≤
      stake (effectiveBalanceNat second) S + balanceDrift first second S := by
  unfold stake balanceDrift
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => by omega

end EthLib.Consensus
