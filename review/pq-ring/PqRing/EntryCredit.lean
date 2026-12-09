import EthLib.Consensus.WeakSubjectivity
import EthLib.Consensus.Proofs.AttestingSetUpdate

namespace EthLib.Consensus.Ring.EntryCredit

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- Gross effective balance admitted by the loop, including entrants into vacant seats.
Only successful executions use this observation. -/
def enteredStake (config : Config) (s : BeaconState preset fork) :
    List ValidatorIndex → List ValidatorIndex → Gwei → Nat
  | _, [], _ => 0
  | core, i :: tail, budget => Id.run do
    let .ok true := canEnterCore config s core i | return 0
    let .ok balance := effectiveBalanceAt s i | return 0
    if budget < balance then return 0
    let .ok next := enterCore config s core i | return 0
    return balance.toNat + enteredStake config s next tail (budget - balance)

/-- Every admission pays its full effective balance. A successful loop can discard
unused budget, but cannot spend it and keep it. -/
theorem loop_credit {config : Config} {s : BeaconState preset fork}
    {core entrants final : List ValidatorIndex} {budget kept : Gwei}
    (ok : admitEntrants config s core entrants budget = .ok (final, kept)) :
    enteredStake config s core entrants budget + kept.toNat ≤ budget.toNat := by
  induction entrants generalizing core budget with
  | nil => cases ok; simp [enteredStake]
  | cons i tail ih =>
    unfold admitEntrants at ok
    obtain ⟨allowed, can, ok⟩ := bind_ok_iff.mp ok
    cases allowed with
    | false =>
      cases ok
      simp [enteredStake, can]
    | true =>
      obtain ⟨b, bal, ok⟩ := bind_ok_iff.mp ok
      by_cases short : budget < b
      · simp [short, pure, Except.pure] at ok
        simp [enteredStake, can, bal, short, ← ok.2]
      · simp only [short, ↓reduceIte] at ok
        obtain ⟨next, enter, rec⟩ := bind_ok_iff.mp ok
        have bound := ih rec
        have fits : b ≤ budget := UInt64.le_iff_toNat_le.mpr
          (Nat.le_of_not_gt fun h => short (UInt64.lt_iff_toNat_lt.mpr h))
        rw [UInt64.toNat_sub_of_le _ _ fits] at bound
        simp [enteredStake, can, bal, short, enter]
        have := UInt64.le_iff_toNat_le.mp fits
        omega

/-- Three flows in one update, in Gwei. Departures exclude swaps inside the admission loop. -/
structure Flows where
  entered : Nat
  fresh : Nat
  departed : Nat
  deriving Inhabited

/-- Read the flows of a successful update from its input state. A leak earns no fresh churn. -/
def flows (c : Config) (s : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch)
    (candidates : List ValidatorIndex) : Except AccessorError Flows := do
  let prev := (← getAttestingSet s pq (← liftArith (subChecked epoch 1))).core.data.toList
  let core := (prev.filter (candidates.contains ·)).eraseDups
  let d ← (prev.filter (!core.contains ·)).eraseDups.foldlM (fun sum i => do
    liftArith (addChecked sum (← effectiveBalanceAt s i))) 0
  if ← inInactivityLeak s then return ⟨0, 0, d.toNat⟩
  let r ← getCoreEntryChurnLimit c s
  let entrants ← getCoreEntrants s core candidates
  return ⟨enteredStake c s core entrants (s.coreEntryBalance pq + r + d), r.toNat, d.toNat⟩

private theorem added {a b k : UInt64} (h : liftArith (addChecked a b) = .ok k) :
    k = a + b ∧ k.toNat = a.toNat + b.toNat := by
  obtain ⟨fits, sum⟩ := addChecked_ok_iff.mp (mapError_ok_iff.mp h)
  exact ⟨UInt64.toNat_inj.mp (by rw [sum, UInt64.toNat_add, Nat.mod_eq_of_lt fits]), sum⟩

/-- The successful state update pays for entrants and retains only unspent credit. -/
theorem update_credit {c : Config} {s out : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates final : List ValidatorIndex}
    (ok : updateCore c s pq epoch candidates = .ok (out, final)) :
    ∃ f, flows c s pq epoch candidates = .ok f ∧
      f.entered + (out.coreEntryBalance pq).toNat ≤
        (s.coreEntryBalance pq).toNat + f.fresh + f.departed := by
  unfold updateCore at ok
  obtain ⟨prev, hp, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨set, hs, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨d, hd, ok⟩ := bind_ok_iff.mp ok
  simp only [bind, Except.bind] at hd
  obtain ⟨leak, hl, ok⟩ := bind_ok_iff.mp ok
  cases leak with
  | true =>
    obtain ⟨b, hb, ok⟩ := bind_ok_iff.mp ok
    cases ok
    refine ⟨⟨0, 0, d.toNat⟩, ?_, ?_⟩
    · simp only [flows, hp, hs, hd, hl, bind, Except.bind, ↓reduceIte, pure, Except.pure]
    · simpa using Nat.le_of_eq (added hb).2
  | false =>
    obtain ⟨r, hr, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨b, hb, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨budget, hbudget, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨es, he, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨⟨last, kept⟩, charged, ok⟩ := bind_ok_iff.mp ok
    cases ok
    have bound := loop_credit charged
    obtain ⟨rfl, sum⟩ := added hb
    obtain ⟨rfl, sum'⟩ := added hbudget
    refine ⟨⟨enteredStake c s ((set.core.data.toList.filter (candidates.contains ·)).eraseDups)
      es (s.coreEntryBalance pq + r + d), r.toNat, d.toNat⟩, ?_, ?_⟩
    · simp only [flows, hp, hs, hd, hl, hr, he, bind, Except.bind, Bool.false_eq_true,
        ↓reduceIte, pure, Except.pure]
    · simpa only [sum', sum] using bound

/-- A healthy update leaves less credit than the maximum if each candidate is bounded by it. -/
theorem healthy_closing_lt {c : Config} {s out : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates final : List ValidatorIndex}
    (ok : updateCore c s pq epoch candidates = .ok (out, final))
    (healthy : inInactivityLeak s = .ok false) (positive : 0 < preset.MAX_EFFECTIVE_BALANCE_PQ.toNat)
    (cap : ∀ i ∈ candidates, ∀ b, effectiveBalanceAt s i = .ok b → b ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) :
    (out.coreEntryBalance pq).toNat < preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
  unfold updateCore at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  simp only [healthy, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at ok
  repeat' split at ok <;> try contradiction
  rename_i pair admitted
  obtain ⟨last, kept⟩ := pair
  cases ok
  obtain ⟨_, -, -, -, zero | ⟨i, member, b, bal, lt⟩⟩ := admitEntrants_budget admitted
  · simpa [zero] using positive
  · exact Nat.lt_of_lt_of_le lt (UInt64.le_iff_toNat_le.mp (cap i (mem_of_getCoreEntrants
      (by assumption) i member) b bal))

/-- A span of successful core updates with consecutive epoch numbers and matching credit.
Other beacon-state fields may change between updates. The indices are length, closing credit,
gross entry, non-leak churn and departed balance. -/
inductive Window {preset : Preset} (c : Config) (pq : .pq ≤ fork) (first : Epoch) (opening : Gwei) :
    Nat → Gwei → Nat → Nat → Nat → Prop where
  | nil : Window c pq first opening 0 opening 0 0 0
  | snoc {n e r d : Nat} {s out : BeaconState preset fork} {epoch : Epoch}
      {candidates final : List ValidatorIndex} {f : Flows}
      (before : Window (preset := preset) c pq first opening n (s.coreEntryBalance pq) e r d)
      (atEpoch : epoch.toNat = first.toNat + n)
      (updated : updateCore c s pq epoch candidates = .ok (out, final))
      (read : flows c s pq epoch candidates = .ok f) :
      Window c pq first opening (n+1) (out.coreEntryBalance pq)
        (e + f.entered) (r + f.fresh) (d + f.departed)

/-- Across any span, incoming credit and the two sources of funding cover gross entry and
the credit left over. There is no bound on opening credit and no restriction on leaks. -/
theorem window_credit {c : Config} {pq : .pq ≤ fork} {first opening closing : UInt64}
    {n entered fresh departed : Nat}
    (w : Window (preset := preset) c pq first opening n closing entered fresh departed) :
    entered + closing.toNat ≤ opening.toNat + fresh + departed := by
  induction w with
  | nil => simp
  | snoc _ _ updated read ih =>
    obtain ⟨f, computed, bound⟩ := update_credit updated
    cases Except.ok.inj (computed.symm.trans read)
    omega

/-- Replacing opening credit by the protocol maximum gives a strict bound only with a
strict bound on that opening credit. -/
theorem window_lt_max {c : Config} {pq : .pq ≤ fork} {first opening closing : UInt64}
    {n entered fresh departed : Nat}
    (w : Window (preset := preset) c pq first opening n closing entered fresh departed)
    (small : opening < preset.MAX_EFFECTIVE_BALANCE_PQ) :
    entered < preset.MAX_EFFECTIVE_BALANCE_PQ.toNat + fresh + departed := by
  have := window_credit w
  have := UInt64.lt_iff_toNat_lt.mp small
  omega

/-- The period returned by the PQ function at 33.7 million ETH of attesting-set stake. -/
theorem mainnet_period {state : BeaconState Preset.mainnet .pq}
    (total : getTotalActiveBalance state = .ok 33700000000000000) :
    computeWeakSubjectivityPeriod Config.mainnet state = .ok 1150 := by
  have ex : getExitChurnLimit Config.mainnet state = .ok 1028000000000 := by
    rw [getExitChurnLimit, total]; rfl
  have ac : getActivationChurnLimit Config.mainnet state = .ok 256000000000 := by
    rw [getActivationChurnLimit, ex]; rfl
  have co : getConsolidationChurnLimit Config.mainnet state = .ok 514000000000 := by
    rw [getConsolidationChurnLimit, ite_eq_left (by decide), total]; rfl
  have en : getCoreEntryChurnLimit Config.mainnet state = .ok 257000000000 := by
    rw [getCoreEntryChurnLimit, co]; rfl
  unfold computeWeakSubjectivityPeriod computeWeakSubjectivityPeriodGloas
  simp only [ite_eq_left (show Base.Fork.glamsterdam ≤ .pq by decide), total, gloasWeightedChurn,
    ex, ac, co, en, ite_eq_left (show Base.Fork.pq ≤ .pq by decide)]
  rfl

end EthLib.Consensus.Ring.EntryCredit
