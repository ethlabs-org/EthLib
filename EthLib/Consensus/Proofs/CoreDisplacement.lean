module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.Models.Stake

/-!
# Proofs: the core stake that the entry loop displaces

From PQ the entry loop of `update_core` (`admitEntrants`) admits entrants one by one.

An entrant into a full core replaces the lowest-balance core validator, whose effective balance
is below the entrant's, and every entrant is charged to the entry budget.

So the validators of the starting core that the loop removes weigh at most what it admits, and
so at most the budget (`AdmitSteps.displaced_le`).

This is the core half of the near-window bound of r832 (2): a source attester of the core that a
later set omits with no exit was displaced, within the entry budget, or left the candidates.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The effective balance at an index as a natural number, 0 where the read fails. -/
def effectiveBalanceNat (state : BeaconState preset fork) (index : ValidatorIndex) : Nat :=
  match effectiveBalanceAt state index with
  | .ok balance => balance.toNat
  | .error _ => 0

/-- The lowest-balance validator of a full core weighs less than an entrant that can enter it. -/
private theorem lowest_lt_of_canEnterCore {state : BeaconState preset fork}
    {core : List ValidatorIndex} {index lowest : ValidatorIndex} {balance : Gwei}
    (full : config.CORE_SIZE.toNat ≤ core.length)
    (admitted : canEnterCore config state core index = .ok true)
    (lowestOk : getLowestBalanceCoreValidator state core = .ok lowest)
    (balanceOk : effectiveBalanceAt state index = .ok balance) :
    effectiveBalanceNat state lowest < balance.toNat := by
  unfold canEnterCore at admitted
  simp only [Nat.not_lt.mpr full, ↓reduceIte, lowestOk, bind, Except.bind] at admitted
  unfold effectiveBalanceNat
  cases lowestBalance : effectiveBalanceAt state lowest with
  | error => simp [lowestBalance] at admitted
  | ok low =>
    simp only [lowestBalance, balanceOk, pure, Except.pure, Except.ok.injEq,
      decide_eq_true_eq] at admitted
    exact UInt64.lt_iff_toNat_lt.mp admitted

/-- Admission steps remove from a set of starting core validators at most the balance they admit.

Each step removes at most the lowest-balance validator of a full core, which weighs less than the
entrant that takes its seat. -/
theorem AdmitSteps.displaced_le {state : BeaconState preset fork}
    {core reached : List ValidatorIndex} {budget remaining : Gwei}
    {entered : List (ValidatorIndex × Gwei)}
    (steps : AdmitSteps config state core budget entered reached remaining) :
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
        exact Nat.le_of_lt (lowest_lt_of_canEnterCore full admitted lowestOk balanceOk)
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
    (computed : admitEntrants config state core entrants budget = .ok (core', kept))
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

end EthLib.Consensus
