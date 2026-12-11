module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.CoreUpdateEquivalence
public import EthLib.Consensus.Proofs.Models.Stake
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the core stake that the entry loop displaces

From PQ the entry loop of `update_core` (`admitEntrants`) admits entrants one by one.

An entrant into a full core replaces the core validator with the lowest effective balance.

That validator weighs at most the entrant, and every entrant is charged to the entry budget.

So the loop removes from the starting core at most what it admits (`AdmitSteps.displaced_le`).

It therefore removes at most the budget.

This is the core half of the near-window bound of r832 (2).

A core voter that a later set omits was displaced within the budget, or left the candidates.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config}
variable {epoch : Epoch}

/-- The effective balance at an index as a natural number, 0 where the read fails. -/
def effectiveBalanceNat (state : BeaconState preset fork) (index : ValidatorIndex) : Nat :=
  match effectiveBalanceAt state index with
  | .ok balance => balance.toNat
  | .error _ => 0

/-- Ring PQ `get_core_rank` at a8b0e5ed6 sorts first by checked balance deficit. -/
private theorem rank_deficit {state : BeaconState preset fork} {index : ValidatorIndex}
    {rank : Gwei × Nat × ValidatorIndex} (read : getCoreRank state epoch index = .ok rank) :
    rank.1.toNat + effectiveBalanceNat state index = preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
  unfold getCoreRank at read
  obtain ⟨balance, balanceOk, read⟩ := bind_ok_iff.mp read
  unfold coreRank at read
  obtain ⟨_, -, read⟩ := bind_ok_iff.mp read
  obtain ⟨deficit, diff, read⟩ := bind_ok_iff.mp read
  cases read
  simp only [liftArith, mapError_ok_iff, subChecked_ok_iff] at diff
  simp only [effectiveBalanceNat, balanceOk]
  omega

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

The budget is the opening `core_entry_balance`, the core entry churn and what left (r832).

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
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimit config state = .ok limit →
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

/-- A validator of the registry that is active at the epoch and not slashed is a candidate.

So a validator that is not a candidate was slashed, is not yet active or has exited. -/
theorem mem_getAttestingCandidates {state : BeaconState preset fork} {epoch : Epoch}
    {candidates : List ValidatorIndex}
    (computed : getAttestingCandidates state epoch = .ok candidates) {index : ValidatorIndex}
    {validator : Validator} (read : state.validators.data[index.toNat]? = some validator)
    (active : isActiveValidator validator epoch = true) (unslashed : validator.slashed = false) :
    index ∈ candidates := by
  unfold getAttestingCandidates at computed
  obtain ⟨-, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp (mapError_ok_iff.mp computed)
  refine List.mem_map.mpr ⟨index.toNat, List.mem_filterMap.mpr
    ⟨(validator, index.toNat), ?_, ?_⟩, by simp [Nat.toUInt64_eq]⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using read)
  · simp [active, unslashed]

/-- A validator that cannot be a candidate at the epoch: its entry is slashed or not active then.

A missing entry counts too, and weighs nothing. -/
def leftCandidates (state : BeaconState preset fork) (epoch : Epoch) (index : ValidatorIndex) :
    Bool :=
  match state.validators.data[index.toNat]? with
  | some validator => !isActiveValidator validator epoch || validator.slashed
  | none => true

/-- What leaves the core in one `update_core` left the candidates, or its budget pays for it.

The balance that the update keeps comes off that budget (r832). -/
theorem updateCore_removed_left {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch previousEpoch : Epoch} {previousSet : AttestingSet preset}
    {candidates core : List ValidatorIndex}
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : updateCore config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    (S : Finset ValidatorIndex) (inside : ∀ v ∈ S, v ∈ previousSet.core.data.toList)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimit config state = .ok limit →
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

/-- What leaves the core in one `compute_core_indices_and_update_churn` left the candidates.

Or its budget pays for it, when the core it reads has at most `CORE_SIZE` members.

This is `updateCore_removed_left` through `computeCoreIndicesFrom_eq_updateCore`.

With no seat that core is empty, so nothing leaves it and no budget is kept. -/
theorem computeCoreIndicesFrom_removed_left {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} {epoch previousEpoch : Epoch} {previousSet : AttestingSet preset}
    {candidates core : List ValidatorIndex}
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    (small : previousSet.core.data.size ≤ config.CORE_SIZE.toNat)
    (stored : AttestingSetsNodup state) (S : Finset ValidatorIndex)
    (inside : ∀ v ∈ S, v ∈ previousSet.core.data.toList)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimit config state = .ok limit →
      limit.toNat ≤ churn) :
    stake (effectiveBalanceNat state) (S.filter (· ∉ core)) + (after.coreEntryBalance pq).toNat ≤
      stake (effectiveBalanceNat state) (S.filter (leftCandidates state epoch · = true)) +
        ((state.coreEntryBalance pq).toNat + churn +
          stake (effectiveBalanceNat state)
            (previousSet.core.data.toList.toFinset.filter
              (leftCandidates state epoch · = true))) := by
  have within : ∀ previousEpoch' previous, liftArith (Uint64.subChecked epoch 1) =
      .ok previousEpoch' → getAttestingSet state pq previousEpoch' = .ok previous →
        previous.core.data.size ≤ config.CORE_SIZE.toNat := fun previousEpoch' previous epochOk
      setOk => by
    obtain rfl : previousEpoch' = previousEpoch :=
      Except.ok.inj (epochOk.symm.trans previousEpochOk)
    obtain rfl : previous = previousSet := Except.ok.inj (setOk.symm.trans previousOk)
    exact small
  by_cases seats : 0 < config.CORE_SIZE.toNat
  · obtain ⟨loopCore, loopOk, same⟩ := computeCoreIndicesFrom_eq_updateCore
      (getAttestingCandidates_spec candidatesOk).1 seats within stored computed
    have bound := updateCore_removed_left candidatesOk loopOk previousEpochOk previousOk S inside
      churnLe
    rwa [show S.filter (· ∉ loopCore) = S.filter (· ∉ core) from
      Finset.filter_congr fun v _ => by rw [same v]] at bound
  · -- No seat: the core read is empty, so `S` is, and the update keeps no budget.
    have noSeats : config.CORE_SIZE.toNat = 0 := by omega
    have kept := computeCoreIndicesFrom_no_seats noSeats within computed
    have empty : S = ∅ := Finset.eq_empty_of_forall_notMem fun v member => by
      have := inside v member
      have size := small
      rw [noSeats] at size
      have nil : previousSet.core.data.toList = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using size)
      rw [nil] at this
      exact List.not_mem_nil this
    subst empty
    simp [stake, kept]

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

/-- The effective-balance drift of a set between two states (r832).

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
