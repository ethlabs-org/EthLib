import EthLib.Consensus.WeakSubjectivity
import EthLib.Consensus.Proofs.AttestingSetUpdate

namespace EthLib.Consensus.Ring.EntryCredit

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {c : Config} {pq : .pq ≤ fork}
  {s out : BeaconState preset fork} {epoch : Epoch} {candidates final : List ValidatorIndex}

/-- Balance lists and fresh churn from one successful update. -/
structure Flows where
  entered : List (ValidatorIndex × Gwei)
  fresh : Gwei
  departed : List (ValidatorIndex × Gwei)

/-- Ring `update_core` at bc90a2e25 admits entrants when healthy or when the retained core is empty.
That branch supplies the admitted prefix and the steps ending at its returned core. -/
def Trace (c : Config) (s out : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch)
    (candidates final : List ValidatorIndex) (f : Flows) : Prop :=
  ∃ prev set, liftArith (subChecked epoch 1) = .ok prev ∧ getAttestingSet s pq prev = .ok set ∧
    let core := (set.core.data.toList.filter (candidates.contains ·)).eraseDups
    f.departed.map (·.1) = (set.core.data.toList.filter (!core.contains ·)).eraseDups ∧
    (∀ p ∈ f.departed, effectiveBalanceAt s p.1 = .ok p.2) ∧
    (((inInactivityLeak s = .ok true ∧ core ≠ []) ∧ final = core.mergeSort ∧ f.entered = [] ∧ f.fresh = 0 ∧
      (out.coreEntryBalance pq).toNat = min ((s.coreEntryBalance pq).toNat + coreBalanceSum f.departed)
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ∨
    ((inInactivityLeak s = .ok false ∨ core = []) ∧ ∃ budget entrants reached remaining,
      getCoreEntryChurnLimitBeforeDrift c s = .ok f.fresh ∧
      budget.toNat = (s.coreEntryBalance pq).toNat + f.fresh.toNat + coreBalanceSum f.departed ∧
      getCoreEntrants s epoch core candidates = .ok entrants ∧
      f.entered.map (·.1) = entrants.take f.entered.length ∧ final = reached.mergeSort ∧
      AdmitSteps c s epoch core budget f.entered reached remaining ∧
      ((f.entered.length = entrants.length ∧ out.coreEntryBalance pq = 0) ∨
       (∃ head, entrants[f.entered.length]? = some head ∧ canEnterCore c s epoch reached head = .ok false ∧
         out.coreEntryBalance pq = 0) ∨
       (∃ head b, entrants[f.entered.length]? = some head ∧ canEnterCore c s epoch reached head = .ok true ∧
         effectiveBalanceAt s head = .ok b ∧ remaining.toNat < b.toNat ∧ out.coreEntryBalance pq = remaining))))

/-- Every successful update has a trace without re-running admissions. -/
theorem trace_of_update (ok : Consensus.updateCore c s pq epoch candidates = .ok (out, final)) :
    ∃ f, Trace c s out pq epoch candidates final f := by
  obtain ⟨prev, set, left, hp, hs, names, balances, leak | normal⟩ := updateCore_budget ok
  · exact ⟨⟨[], 0, left⟩, prev, set, hp, hs, names, balances,
      .inl ⟨leak.1, leak.2.1, rfl, rfl, leak.2.2⟩⟩
  obtain ⟨rate, budget, es, reached, hr, hb, he, loop, fin⟩ := normal.2
  obtain ⟨entered, rem, pre, steps, stop⟩ := admitEntrants_budget loop
  exact ⟨⟨entered, rate, left⟩, prev, set, hp, hs, names, balances,
    .inr ⟨normal.1, budget, es, reached, rem, hr, hb, he, pre, fin, steps, stop⟩⟩

/-- The sum uses gross admissions, including admissions into vacancies.

The waiting stop keeps its exact remainder; exhaustion and a blocked entrant can discard credit. -/
theorem update_credit {f : Flows} (trace : Trace c s out pq epoch candidates final f) :
    coreBalanceSum f.entered + (out.coreEntryBalance pq).toNat ≤
      (s.coreEntryBalance pq).toNat + f.fresh.toNat + coreBalanceSum f.departed := by
  obtain ⟨_, _, -, -, -, -, leak | normal⟩ := trace
  · obtain ⟨-, -, empty, zero, eq⟩ := leak
    simpa [empty, zero, eq, coreBalanceSum] using
      Nat.min_le_left ((s.coreEntryBalance pq).toNat + coreBalanceSum f.departed)
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
  obtain ⟨_, _, _, rem, -, hb, -, -, -, steps, stop⟩ := normal.2
  have spent : rem.toNat + coreBalanceSum f.entered = _ := steps.budget_eq
  have zero : (0 : Gwei).toNat = 0 := rfl
  rcases stop with ⟨-, h⟩ | ⟨_, -, -, h⟩ | ⟨_, _, -, -, -, -, h⟩ <;> rw [h] <;> omega

/-- A healthy update leaves less credit than the maximum if every candidate is bounded by it. -/
theorem healthy_closing_lt (ok : Consensus.updateCore c s pq epoch candidates = .ok (out, final))
    (healthy : inInactivityLeak s = .ok false) (positive : 0 <
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (cap : ∀ i ∈ candidates, ∀ b, effectiveBalanceAt s i = .ok b → b ≤
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA) :
    (out.coreEntryBalance pq).toNat < preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  obtain ⟨_, _, _, -, -, -, -, leak | normal⟩ := updateCore_budget ok
  · have impossible := leak.1.1
    rw [healthy] at impossible
    cases impossible
  obtain ⟨_, _, es, _, -, -, he, loop, -⟩ := normal.2
  obtain ⟨entered, rem, -, -, stop⟩ := admitEntrants_budget loop
  rcases stop with ⟨-, zero⟩ | ⟨_, -, -, zero⟩ | ⟨head, b, pos, -, bal, lt, kept⟩
  · simpa [zero] using positive
  · simpa [zero] using positive
  · rw [kept]; exact Nat.lt_of_lt_of_le lt (UInt64.le_iff_toNat_le.mp (cap head
      (mem_of_getCoreEntrants he head (List.mem_of_getElem? pos)) b bal))

/-- Consecutive successful core updates with matching carry.

Other beacon-state fields may change between updates.

The indices count epochs, closing credit, admissions, churn and departures. -/
inductive Window {preset : Preset} (c : Config) (pq : .pq ≤ fork) (first : Epoch) (opening : Gwei) :
    Nat → Gwei → Nat → Nat → Nat → Prop where
  | nil : Window c pq first opening 0 opening 0 0 0
  | snoc {n e r d : Nat} {s out : BeaconState preset fork} {epoch : Epoch}
      {candidates final : List ValidatorIndex} {f : Flows}
      (before : Window (preset := preset) c pq first opening n (s.coreEntryBalance pq) e r d)
      (atEpoch : epoch.toNat = first.toNat + n)
      (ok : Consensus.updateCore c s pq epoch candidates = .ok (out, final))
      (trace : Trace c s out pq epoch candidates final f) :
      Window c pq first opening (n+1) (out.coreEntryBalance pq)
        (e + coreBalanceSum f.entered) (r + f.fresh.toNat) (d + coreBalanceSum f.departed)

/-- Across any span, incoming credit and the two sources of funding cover a sum.

The sum is gross entry plus the credit left over.

There is no bound on opening credit and no restriction on leaks. -/
theorem window_credit {first opening closing : UInt64} {n entered fresh departed : Nat}
    (w : Window (preset := preset) c pq first opening n closing entered fresh departed) :
    entered + closing.toNat ≤ opening.toNat + fresh + departed := by
  induction w with
  | nil => simp
  | snoc _ _ _ trace ih => have := update_credit trace; omega

/-- A protocol window starts at the upgrade (zero credit).

Or it starts after a successful update whose candidate balances obey the protocol maximum.

No restriction on leak status. -/
inductive Opening (c : Config) (preset : Preset) (fork : Base.Fork) : Gwei → Prop where
  | upgrade : Opening c preset fork 0
  | afterUpdate {s out : BeaconState preset fork} {pq : .pq ≤ fork} {epoch candidates final}
      (ok : Consensus.updateCore c s pq epoch candidates = .ok (out, final))
      (cap : ∀ i ∈ candidates, ∀ b, effectiveBalanceAt s i = .ok b → b ≤
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA) :
      Opening c preset fork (out.coreEntryBalance pq)

/-- All protocol windows obey the non-strict MAX bound, even if they start in a leak. -/
theorem window_le_max {first opening closing : UInt64} {n entered fresh departed : Nat}
    (start : Opening c preset fork opening)
    (w : Window (preset := preset) c pq first opening n closing entered fresh departed) :
    entered + closing.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + fresh + departed := by
  have bound := window_credit w
  suffices opening.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat by omega
  cases start with
  | upgrade => exact Nat.zero_le _
  | afterUpdate ok cap =>
    obtain ⟨f, _, _, -, -, -, -, leak | normal⟩ := trace_of_update ok
    · rw [leak.2.2.2.2]; exact Nat.min_le_right ..
    obtain ⟨_, es, _, rem, -, -, he, -, -, _, stop⟩ := normal.2
    rcases stop with ⟨-, zero⟩ | ⟨_, -, -, zero⟩ | ⟨head, b, pos, -, bal, lt, kept⟩
    · rw [zero]; exact Nat.zero_le _
    · rw [zero]; exact Nat.zero_le _
    · rw [kept]; exact Nat.le_trans (Nat.le_of_lt lt) (UInt64.le_iff_toNat_le.mp
        (cap head (mem_of_getCoreEntrants he head (List.mem_of_getElem? pos)) b bal))

/-- The strict MAX corollary retains closing credit. -/
theorem window_lt_max {first opening closing : UInt64} {n entered fresh departed : Nat}
    (w : Window (preset := preset) c pq first opening n closing entered fresh departed)
    (small : opening < preset.MAX_EFFECTIVE_BALANCE_ELECTRA) :
    entered + closing.toNat < preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + fresh + departed := by
  have := window_credit w
  have := UInt64.lt_iff_toNat_lt.mp small
  omega

/-- At fixed active stake, only the numerator changes with the core (PQ 613c2731b).

From pq-orbit 5f07d0fe8 the churn counts exits at 2/3.

It counts the core entry churn, which is the exit churn, at 1/3.
-/
private theorem mainnet_period_eq {state : BeaconState Preset.mainnet .pq} {stake : Gwei}
    (total : getTotalActiveBalance state = .ok 33700000000000000)
    (core : getTotalCoreBalance state (by decide) = .ok stake) :
    computeWeakSubjectivityPeriod Config.mainnet state =
      (balanceChurnPeriod 256 stake 1627333333332).mapError .arith := by
  have ex : getExitChurnLimit Config.mainnet state = .ok 1028000000000 := by
    rw [getExitChurnLimit, total]; rfl
  have ac : getActivationChurnLimit Config.mainnet state = .ok 256000000000 := by
    rw [getActivationChurnLimit, ex]; rfl
  have co : getConsolidationChurnLimit Config.mainnet state = .ok 514000000000 := by
    rw [getConsolidationChurnLimit, ite_eq_left (by decide), total]; rfl
  have en : getCoreEntryChurnLimit Config.mainnet state = .ok 1028000000000 := ex
  unfold computeWeakSubjectivityPeriod computeWeakSubjectivityPeriodGloas
  simp only [ite_eq_left (show Base.Fork.glamsterdam ≤ .pq by decide),
    dite_eq_left (by decide : Base.Fork.pq ≤ .pq), core, gloasWeightedChurn,
    ex, ac, co, en, ite_eq_left (show Base.Fork.pq ≤ .pq by decide)]
  rfl

/-- With an empty orbit, the whole 33.7 million ETH funds the numerator. -/
theorem mainnet_period {state : BeaconState Preset.mainnet .pq}
    (total : getTotalActiveBalance state = .ok 33700000000000000)
    (core : getTotalCoreBalance state (by decide) = .ok 33700000000000000) :
    computeWeakSubjectivityPeriod Config.mainnet state = .ok 1291 := by
  rw [mainnet_period_eq total core]
  rfl

/-- At the maximum orbit stake of 16,777,216 ETH the churn stays the same. -/
theorem mainnet_period_full_orbit {state : BeaconState Preset.mainnet .pq}
    (total : getTotalActiveBalance state = .ok 33700000000000000)
    (core : getTotalCoreBalance state (by decide) = .ok 16922784000000000) :
    computeWeakSubjectivityPeriod Config.mainnet state = .ok 775 := by
  rw [mainnet_period_eq total core]
  rfl

end EthLib.Consensus.Ring.EntryCredit
