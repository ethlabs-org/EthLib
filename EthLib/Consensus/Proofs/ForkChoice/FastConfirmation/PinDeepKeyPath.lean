module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointKeys
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepGeneric
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointRun
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow

/-!
# The deep PQ pin's ledger bridge, key by key

`pinDeepLedgerBridge` prices each set of a branch's core updates once, at the pin's price.

This file splits it into one term per key in two forms.

The signed form has one entry per event, as `PinJointKeys.pinLedgerBridge_le` does for depth 4.

The set form prices each set once per key, as `PinDeepGeneric.setTerm` and `creditTerm` read it.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinDeepKeyPath

open Base Uint64 Models PinJointKeys

variable {preset : Preset} {fork : Fork} {config : Config}

/-- **The deep bridge is at most each key's signed events, summed.**

A's admissions weigh `2` and its displacements `1`; B's admissions `1` and displacements `2`.

Each branch's credits weigh `3`. -/
theorem pinDeepLedgerBridge_le (pq : .pq ≤ fork) (price : ValidatorIndex → ℕ)
    (updatesA updatesB : List (BeaconState preset fork))
    (removedA removedB U : Finset ValidatorIndex)
    (admA : ∀ x ∈ updatesA, updateWritten config pq x \ updateRead pq x ⊆ U)
    (admB : ∀ x ∈ updatesB, updateWritten config pq x \ updateRead pq x ⊆ U)
    (dispA : ∀ x ∈ updatesA, updateDisplaced config pq x ⊆ U)
    (dispB : ∀ x ∈ updatesB, updateDisplaced config pq x ⊆ U)
    (credA : ∀ x ∈ updatesA, creditedAt pq x ⊆ U) (credB : ∀ x ∈ updatesB, creditedAt pq x ⊆ U)
    (paidA : ∀ x ∈ updatesA, creditedAt pq x ⊆ removedA)
    (paidB : ∀ x ∈ updatesB, creditedAt pq x ⊆ removedB)
    (onceA : ∀ v ∈ U, (updatesA.map fun x => if v ∈ creditedAt pq x then 1 else 0).sum ≤ 1)
    (onceB : ∀ v ∈ U, (updatesB.map fun x => if v ∈ creditedAt pq x then 1 else 0).sum ≤ 1) :
    pinDeepLedgerBridge config pq price updatesA updatesB removedA removedB ≤
      ∑ v ∈ U, (eventSum (fun x => updateWritten config pq x \ updateRead pq x)
          (fun x v => (price v : ℤ) - effectiveBalanceNat x v) updatesB v +
        2 * eventSum (fun x => updateWritten config pq x \ updateRead pq x)
          (fun x v => (price v : ℤ) - effectiveBalanceNat x v) updatesA v +
        2 * eventSum (updateDisplaced config pq)
          (fun x v => (price v : ℤ) - effectiveBalanceNat x v) updatesB v +
        eventSum (updateDisplaced config pq)
          (fun x v => (price v : ℤ) - effectiveBalanceNat x v) updatesA v +
        3 * eventSum (creditedAt pq) (fun x v => (effectiveBalanceNat x v : ℤ) - price v)
          updatesA v +
        3 * eventSum (creditedAt pq) (fun x v => (effectiveBalanceNat x v : ℤ) - price v)
          updatesB v) := by
  have sA := spend_le (fun x => updateWritten config pq x \ updateRead pq x) price updatesA U admA
  have sB := spend_le (fun x => updateWritten config pq x \ updateRead pq x) price updatesB U admB
  have dA := spend_le (updateDisplaced config pq) price updatesA U dispA
  have dB := spend_le (updateDisplaced config pq) price updatesB U dispB
  have cA := credits_le (creditedAt pq) price updatesA U removedA credA paidA onceA
  have cB := credits_le (creditedAt pq) price updatesB U removedB credB paidB onceB
  have admSum : ∀ us : List (BeaconState preset fork), coreAdmittedSum config pq us =
      (us.map fun x => stake (effectiveBalanceNat x)
        (updateWritten config pq x \ updateRead pq x)).sum := fun _ => rfl
  have dispSum : ∀ us : List (BeaconState preset fork), coreDisplacedSum config pq us =
      (us.map fun x => stake (effectiveBalanceNat x) (updateDisplaced config pq x)).sum :=
    fun _ => rfl
  unfold pinDeepLedgerBridge
  rw [coreAdmittedSet_eq_unionOf, coreAdmittedSet_eq_unionOf, coreDisplacedSet_eq_unionOf,
    coreDisplacedSet_eq_unionOf, admSum, admSum, dispSum, dispSum, coreDepartedSum_eq,
    coreDepartedSum_eq]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast at sA sB dA dB cA cB ⊢
  linarith

/-! ## The set form: each set prices a key once -/

/-- One key's prices at the events of one kind on a branch, in the updates' order. -/
def eventPrices (S : BeaconState preset fork → Finset ValidatorIndex)
    (updates : List (BeaconState preset fork)) (v : ValidatorIndex) : List ℕ :=
  (updates.filter fun u => decide (v ∈ S u)).map fun u => effectiveBalanceNat u v

/-- A key has no event of a kind exactly when it is outside the union of that kind's sets. -/
theorem eventPrices_eq_nil (S : BeaconState preset fork → Finset ValidatorIndex)
    (updates : List (BeaconState preset fork)) (v : ValidatorIndex) :
    eventPrices S updates v = [] ↔ v ∉ unionOf S updates := by
  induction updates with
  | nil => simp [eventPrices, unionOf]
  | cons u rest ih =>
    simp only [eventPrices, List.filter_cons, unionOf, Finset.mem_union, not_or] at ih ⊢
    by_cases h : v ∈ S u <;> simp [h, ih]

/-- The events' prices, summed over a set of keys that holds every event, are the sets' stakes. -/
theorem sum_eventPrices (S : BeaconState preset fork → Finset ValidatorIndex)
    (updates : List (BeaconState preset fork)) (U : Finset ValidatorIndex)
    (inside : ∀ u ∈ updates, S u ⊆ U) :
    ∑ v ∈ U, ((eventPrices S updates v).sum : ℤ) =
      ((updates.map fun u => stake (effectiveBalanceNat u) (S u)).sum : ℕ) := by
  induction updates with
  | nil => simp [eventPrices]
  | cons u rest ih =>
    have tail := ih fun w member => inside w (List.mem_cons_of_mem _ member)
    have head : (stake (effectiveBalanceNat u) (S u) : ℤ) =
        ∑ v ∈ U, if v ∈ S u then (effectiveBalanceNat u v : ℤ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (inside u List.mem_cons_self)]
      simp [stake]
    have each : ∀ v, ((eventPrices S (u :: rest) v).sum : ℤ) =
        (if v ∈ S u then (effectiveBalanceNat u v : ℤ) else 0) +
          ((eventPrices S rest v).sum : ℤ) := by
      intro v
      by_cases h : v ∈ S u <;> simp [eventPrices, h]
    simp only [each, Finset.sum_add_distrib, tail, List.map_cons, List.sum_cons]
    push_cast
    rw [head]

/-- **A set's price less its events' prices is each key's set term, summed.** -/
theorem spend_eq_setTerm (S : BeaconState preset fork → Finset ValidatorIndex)
    (price : ValidatorIndex → ℕ) (updates : List (BeaconState preset fork))
    (U : Finset ValidatorIndex) (inside : ∀ u ∈ updates, S u ⊆ U) :
    (stake price (unionOf S updates) : ℤ) -
        ((updates.map fun u => stake (effectiveBalanceNat u) (S u)).sum : ℕ) =
      ∑ v ∈ U, PinDeepGeneric.setTerm 1 (price v) (eventPrices S updates v) := by
  have sub : unionOf S updates ⊆ U := by
    intro v member
    induction updates with
    | nil => simp [unionOf] at member
    | cons u rest ih =>
      rcases Finset.mem_union.mp member with now | later
      · exact inside u List.mem_cons_self now
      · exact ih (fun w m => inside w (List.mem_cons_of_mem _ m)) later
  have priced : (stake price (unionOf S updates) : ℤ) =
      ∑ v ∈ U, if eventPrices S updates v = [] then 0 else (price v : ℤ) := by
    rw [show (fun v => if eventPrices S updates v = [] then (0 : ℤ) else (price v : ℤ)) =
        fun v => if v ∈ unionOf S updates then (price v : ℤ) else 0 from
      funext fun v => by by_cases h : v ∈ unionOf S updates <;>
        simp [h, (eventPrices_eq_nil S updates v).not_left]]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr sub]
    simp [stake]
  rw [priced, ← sum_eventPrices S updates U inside, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [PinDeepGeneric.setTerm]

/-- **A branch's credits less its removals are at most each key's credit term, summed.** -/
theorem credits_le_creditTerm (C : BeaconState preset fork → Finset ValidatorIndex)
    (price : ValidatorIndex → ℕ) (updates : List (BeaconState preset fork))
    (U removed : Finset ValidatorIndex) (inside : ∀ u ∈ updates, C u ⊆ U) :
    ((updates.map fun u => stake (effectiveBalanceNat u) (C u)).sum : ℤ) -
        (stake price removed : ℤ) ≤
      ∑ v ∈ U, PinDeepGeneric.creditTerm 1 (price v) (eventPrices C updates v)
        (decide (v ∈ removed)) := by
  have inputs := sum_eventPrices C updates U inside
  have removals : ∑ v ∈ U, (if v ∈ removed then (price v : ℤ) else 0) ≤
      (stake price removed : ℤ) := by
    rw [Finset.sum_ite_mem]
    have := (Nat.cast_le (α := ℤ)).mpr
      (Finset.sum_le_sum_of_subset (f := price)
        (Finset.inter_subset_right (s₁ := U) (s₂ := removed)))
    push_cast at this
    simpa [stake] using this
  have each : ∀ v, PinDeepGeneric.creditTerm 1 (price v) (eventPrices C updates v)
      (decide (v ∈ removed)) = ((eventPrices C updates v).sum : ℤ) -
        if v ∈ removed then (price v : ℤ) else 0 := by
    intro v
    by_cases h : v ∈ removed <;> simp [PinDeepGeneric.creditTerm, h]
  simp only [each, Finset.sum_sub_distrib]
  push_cast at inputs ⊢
  rw [inputs]
  linarith

/-- A set term at weight `k` is `k` times the set term at weight `1`. -/
theorem setTerm_eq_mul (k s : ℕ) (events : List ℕ) :
    PinDeepGeneric.setTerm k s events = k * PinDeepGeneric.setTerm 1 s events := by
  unfold PinDeepGeneric.setTerm
  push_cast
  ring

/-- A credit term at weight `k` is `k` times the credit term at weight `1`. -/
theorem creditTerm_eq_mul (k s : ℕ) (credits : List ℕ) (removed : Bool) :
    PinDeepGeneric.creditTerm k s credits removed =
      k * PinDeepGeneric.creditTerm 1 s credits removed := by
  unfold PinDeepGeneric.creditTerm
  push_cast
  ring

/-- **The deep bridge is at most each key's set and credit terms, summed.**

Each set prices a key once, so the bound does not grow with the number of updates. -/
theorem pinDeepLedgerBridge_le_setTerms (pq : .pq ≤ fork) (price : ValidatorIndex → ℕ)
    (updatesA updatesB : List (BeaconState preset fork))
    (removedA removedB U : Finset ValidatorIndex)
    (admA : ∀ x ∈ updatesA, updateWritten config pq x \ updateRead pq x ⊆ U)
    (admB : ∀ x ∈ updatesB, updateWritten config pq x \ updateRead pq x ⊆ U)
    (dispA : ∀ x ∈ updatesA, updateDisplaced config pq x ⊆ U)
    (dispB : ∀ x ∈ updatesB, updateDisplaced config pq x ⊆ U)
    (credA : ∀ x ∈ updatesA, creditedAt pq x ⊆ U)
    (credB : ∀ x ∈ updatesB, creditedAt pq x ⊆ U) :
    pinDeepLedgerBridge config pq price updatesA updatesB removedA removedB ≤
      ∑ v ∈ U, (PinDeepGeneric.setTerm 1 (price v)
          (eventPrices (fun x => updateWritten config pq x \ updateRead pq x) updatesB v) +
        PinDeepGeneric.setTerm 2 (price v)
          (eventPrices (fun x => updateWritten config pq x \ updateRead pq x) updatesA v) +
        PinDeepGeneric.setTerm 2 (price v) (eventPrices (updateDisplaced config pq) updatesB v) +
        PinDeepGeneric.setTerm 1 (price v) (eventPrices (updateDisplaced config pq) updatesA v) +
        PinDeepGeneric.creditTerm 3 (price v) (eventPrices (creditedAt pq) updatesA v)
          (decide (v ∈ removedA)) +
        PinDeepGeneric.creditTerm 3 (price v) (eventPrices (creditedAt pq) updatesB v)
          (decide (v ∈ removedB))) := by
  have sA := spend_eq_setTerm (fun x => updateWritten config pq x \ updateRead pq x) price
    updatesA U admA
  have sB := spend_eq_setTerm (fun x => updateWritten config pq x \ updateRead pq x) price
    updatesB U admB
  have dA := spend_eq_setTerm (updateDisplaced config pq) price updatesA U dispA
  have dB := spend_eq_setTerm (updateDisplaced config pq) price updatesB U dispB
  have cA := credits_le_creditTerm (creditedAt pq) price updatesA U removedA credA
  have cB := credits_le_creditTerm (creditedAt pq) price updatesB U removedB credB
  have admSum : ∀ us : List (BeaconState preset fork), coreAdmittedSum config pq us =
      (us.map fun x => stake (effectiveBalanceNat x)
        (updateWritten config pq x \ updateRead pq x)).sum := fun _ => rfl
  have dispSum : ∀ us : List (BeaconState preset fork), coreDisplacedSum config pq us =
      (us.map fun x => stake (effectiveBalanceNat x) (updateDisplaced config pq x)).sum :=
    fun _ => rfl
  unfold pinDeepLedgerBridge
  rw [coreAdmittedSet_eq_unionOf, coreAdmittedSet_eq_unionOf, coreDisplacedSet_eq_unionOf,
    coreDisplacedSet_eq_unionOf, admSum, admSum, dispSum, dispSum, coreDepartedSum_eq,
    coreDepartedSum_eq]
  simp only [setTerm_eq_mul 2, creditTerm_eq_mul 3, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast at sA sB dA dB cA cB ⊢
  linarith

/-! ## One key on one branch, at any number of updates -/

variable {checks : SignatureChecks}

/-- A key's rise at an end: its effective balance after the end above that before. -/
def keyRise (i : ℕ) (z w : ForkedBeaconState preset) : ℤ :=
  ((effectiveAt w i - effectiveAt z i : ℕ) : ℤ)

/-- A key's fall at an end: its effective balance before the end above that after. -/
def keyFall (i : ℕ) (z w : ForkedBeaconState preset) : ℤ :=
  ((effectiveAt z i - effectiveAt w i : ℕ) : ℤ)

/-- Whether one of the updates has the key in its set and runs in epoch `e` or later. -/
def follows (S : BeaconState preset fork → Finset ValidatorIndex)
    (updates : List (BeaconState preset fork)) (v : ValidatorIndex) (e : ℕ) : Bool :=
  updates.any fun x => decide (v ∈ S x) && decide (e < (getCurrentEpoch x).toNat + 1)

/-- A key's moves at the ends up to one update, read as its price there, are within its ends.

They lie between its falls and its rises at those ends. -/
private theorem prefix_bounds {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (i : ℕ) (T : ℕ) (d : ℤ)
    (read : d = run.endAmount fun z w =>
      if (getCurrentEpoch z.state).toNat < T then keyEndMove i z w else 0) :
    -run.endAmount (fun z w => if (getCurrentEpoch z.state).toNat < T then keyFall i z w else 0)
      ≤ d ∧
    d ≤ run.endAmount fun z w =>
      if (getCurrentEpoch z.state).toNat < T then keyRise i z w else 0 := by
  rw [read, ← run.endAmount_neg]
  constructor
  · refine run.endAmount_mono_of_le _ _ fun z w => ?_
    split
    · simp only [keyEndMove, keyFall]
      have := Int.natCast_nonneg (effectiveAt w i - effectiveAt z i)
      linarith
    · simp
  · refine run.endAmount_mono_of_le _ _ fun z w => ?_
    split
    · simp only [keyEndMove, keyRise]
      have := Int.natCast_nonneg (effectiveAt z i - effectiveAt w i)
      linarith
    · simp

/-- An end amount of a nonnegative part under a condition is at most that under a weaker one. -/
private theorem endAmount_ite_mono {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (f : ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    (nonneg : ∀ z w, 0 ≤ f z w) (P Q : ForkedBeaconState preset → Prop) [DecidablePred P]
    [DecidablePred Q] (imp : ∀ z, P z → Q z) :
    run.endAmount (fun z w => if P z then f z w else 0) ≤
      run.endAmount (fun z w => if Q z then f z w else 0) :=
  run.endAmount_mono_of_le _ _ fun z w => by
    by_cases p : P z
    · simp [p, imp z p]
    · simp only [p, ↓reduceIte]; split <;> simp [nonneg z w]

/-- An end amount under a condition that never holds is `0`. -/
private theorem endAmount_ite_false {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (f : ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    (P : ForkedBeaconState preset → Prop) [DecidablePred P] (never : ∀ z, ¬ P z) :
    run.endAmount (fun z w => if P z then f z w else 0) = 0 := by
  have zero := run.endAmount_const_mul 0 (fun _ _ => 0)
  simp only [zero_mul] at zero
  have same : (fun z w => if P z then f z w else 0) = fun _ _ => (0 : ℤ) :=
    funext fun z => funext fun w => by simp [never z]
  rw [same, zero]

/-- A key in one update's set is in the union of the sets. -/
theorem mem_unionOf {S : BeaconState preset fork → Finset ValidatorIndex}
    {updates : List (BeaconState preset fork)} {x : BeaconState preset fork} {v : ValidatorIndex}
    (member : x ∈ updates) (inS : v ∈ S x) : v ∈ unionOf S updates := by
  induction updates with
  | nil => simp at member
  | cons y rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact Finset.mem_union_left _ inS
    · exact Finset.mem_union_right _ (ih later)

/-- **One set term of one key: its weight times its falls up to the set's last event.**

The key's uplift `u` adds the weight once when the set holds it. -/
theorem setTerm_le_ends {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (updates : List (BeaconState preset fork))
    (read : ∀ x ∈ updates, ∀ i, (balanceAt x i : ℤ) - balanceAt split i =
      run.endAmount fun z w =>
        if (getCurrentEpoch z.state).toNat < (getCurrentEpoch x).toNat + 1 then
          keyEndMove i z w
        else 0)
    (S : BeaconState preset fork → Finset ValidatorIndex) (k : ℕ) (v : ValidatorIndex) (u : ℕ) :
    PinDeepGeneric.setTerm k (balanceAt split v.toNat + u) (eventPrices S updates v) ≤
      k * run.endAmount (fun z w =>
        if follows S updates v (getCurrentEpoch z.state).toNat then keyFall v.toNat z w else 0) +
        k * (if eventPrices S updates v = [] then 0 else (u : ℤ)) := by
  have kNonneg : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  by_cases none : eventPrices S updates v = []
  · have never : ∀ z : ForkedBeaconState preset,
        ¬ follows S updates v (getCurrentEpoch z.state).toNat = true := by
      intro z hz
      obtain ⟨x, member, hx⟩ := List.any_eq_true.mp hz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (eventPrices_eq_nil S updates v).mp none (mem_unionOf member hx.1)
    rw [none, endAmount_ite_false run _ _ never]
    simp [PinDeepGeneric.setTerm]
  -- The first event prices the key at an update whose falls bound the gap.
  obtain ⟨p, rest, hev⟩ : ∃ p rest, eventPrices S updates v = p :: rest := by
    cases h : eventPrices S updates v with
    | nil => exact absurd h none
    | cons p rest => exact ⟨p, rest, rfl⟩
  have pMem : p ∈ eventPrices S updates v := by rw [hev]; exact List.mem_cons_self
  obtain ⟨x, xMem, hp⟩ := List.mem_map.mp pMem
  have xIn := List.mem_filter.mp xMem
  have inS : v ∈ S x := by simpa using xIn.2
  have bounds := prefix_bounds run v.toNat ((getCurrentEpoch x).toNat + 1) _
    (read x xIn.1 v.toNat)
  have widen := endAmount_ite_mono run (keyFall v.toNat) (fun z w => Int.natCast_nonneg _)
    (fun z => (getCurrentEpoch z.state).toNat < (getCurrentEpoch x).toNat + 1)
    (fun z => follows S updates v (getCurrentEpoch z.state).toNat = true)
    (fun z lt => List.any_eq_true.mpr ⟨x, xIn.1, by simp [inS, lt]⟩)
  have total : ((eventPrices S updates v).sum : ℤ) ≥ (balanceAt x v.toNat : ℤ) := by
    rw [hev]
    simp only [List.sum_cons, Nat.cast_add]
    have : (0 : ℤ) ≤ (rest.sum : ℤ) := Int.natCast_nonneg _
    rw [← hp, effectiveBalanceNat_eq_balanceAt]
    omega
  set E := run.endAmount (fun z w =>
    if follows S updates v (getCurrentEpoch z.state).toNat then keyFall v.toNat z w else 0)
  have gap : ((balanceAt split v.toNat + u : ℕ) : ℤ) - ((eventPrices S updates v).sum : ℤ) ≤
      E + u := by
    rw [Nat.cast_add]
    have := bounds.1
    have := widen
    linarith
  unfold PinDeepGeneric.setTerm
  simp only [none, ↓reduceIte]
  calc (k : ℤ) * ((balanceAt split v.toNat + u : ℕ) : ℤ) -
        (k : ℤ) * ((eventPrices S updates v).sum : ℤ)
      = k * (((balanceAt split v.toNat + u : ℕ) : ℤ) - ((eventPrices S updates v).sum : ℤ)) := by
        ring
    _ ≤ k * (E + u) := Int.mul_le_mul_of_nonneg_left gap kNonneg
    _ = k * E + k * u := by ring

/-- **One credit term of one key: its weight times its rises up to its credit, less its uplift.**

A branch credits the key at most once, and a credited key is removed. -/
theorem creditTerm_le_ends {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (updates : List (BeaconState preset fork))
    (read : ∀ x ∈ updates, ∀ i, (balanceAt x i : ℤ) - balanceAt split i =
      run.endAmount fun z w =>
        if (getCurrentEpoch z.state).toNat < (getCurrentEpoch x).toNat + 1 then
          keyEndMove i z w
        else 0)
    (C : BeaconState preset fork → Finset ValidatorIndex) (k : ℕ) (v : ValidatorIndex) (u : ℕ)
    (removed : Bool) (once : (eventPrices C updates v).length ≤ 1)
    (classified : eventPrices C updates v ≠ [] → removed = true) :
    PinDeepGeneric.creditTerm k (balanceAt split v.toNat + u) (eventPrices C updates v) removed ≤
      k * run.endAmount (fun z w =>
        if follows C updates v (getCurrentEpoch z.state).toNat then keyRise v.toNat z w else 0) -
        k * (if removed then (u : ℤ) else 0) := by
  have kNonneg : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  set E := run.endAmount (fun z w =>
    if follows C updates v (getCurrentEpoch z.state).toNat then keyRise v.toNat z w else 0)
  have eNonneg : 0 ≤ E := by
    have := run.endAmount_mono_of_le (fun _ _ => (0 : ℤ)) (fun z w =>
        if follows C updates v (getCurrentEpoch z.state).toNat then keyRise v.toNat z w else 0)
        fun z w => by
      split
      · exact Int.natCast_nonneg _
      · exact le_refl (0 : ℤ)
    have zero := run.endAmount_const_mul 0 (fun _ _ => 0)
    simp only [zero_mul] at zero
    rw [zero] at this
    exact this
  unfold PinDeepGeneric.creditTerm
  match h : eventPrices C updates v, once with
  | [], _ =>
    simp only [List.sum_nil, Nat.cast_zero, mul_zero, zero_sub]
    cases removed
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, neg_zero, sub_zero]
      exact Int.mul_nonneg kNonneg eNonneg
    · simp only [↓reduceIte]
      push_cast
      have : (0 : ℤ) ≤ balanceAt split v.toNat := Int.natCast_nonneg _
      nlinarith
  | [p], _ =>
    have rem := classified (by rw [h]; exact List.cons_ne_nil p [])
    subst rem
    have pMem : p ∈ eventPrices C updates v := by rw [h]; exact List.mem_cons_self
    obtain ⟨x, xMem, hp⟩ := List.mem_map.mp pMem
    have xIn := List.mem_filter.mp xMem
    have inC : v ∈ C x := by simpa using xIn.2
    have bounds := prefix_bounds run v.toNat ((getCurrentEpoch x).toNat + 1) _
      (read x xIn.1 v.toNat)
    have widen := endAmount_ite_mono run (keyRise v.toNat) (fun z w => Int.natCast_nonneg _)
      (fun z => (getCurrentEpoch z.state).toNat < (getCurrentEpoch x).toNat + 1)
      (fun z => follows C updates v (getCurrentEpoch z.state).toNat = true)
      (fun z lt => List.any_eq_true.mpr ⟨x, xIn.1, by simp [inC, lt]⟩)
    have priceEq : (p : ℤ) = balanceAt x v.toNat := by
      rw [← hp, effectiveBalanceNat_eq_balanceAt]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, ↓reduceIte]
    have gap : (p : ℤ) - ((balanceAt split v.toNat + u : ℕ) : ℤ) ≤ E - u := by
      rw [Nat.cast_add, priceEq]
      have := bounds.2
      linarith
    calc (k : ℤ) * (p : ℤ) - (k : ℤ) * ((balanceAt split v.toNat + u : ℕ) : ℤ)
        = k * ((p : ℤ) - ((balanceAt split v.toNat + u : ℕ) : ℤ)) := by ring
      _ ≤ k * (E - u) := Int.mul_le_mul_of_nonneg_left gap kNonneg
      _ = k * E - k * u := by ring

/-- **One key on one branch: its drift and bridge terms, at most its weighted rises and falls.**

The drift weighs `w` against the key's price at the branch's last state.

Its admissions weigh `kA`, its displacements `kD` and its credits `kC`, each set once.

At an end of epoch `e`, the rise weighs the drift weight before the last epoch.

It adds `kC` while a credit follows.

The fall weighs the drift weight's negation, and `kA` and `kD` while such an event follows.

The uplift `u` weighs the rest. -/
theorem keyBranch_le (pq : .pq ≤ fork) {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (updates : List (BeaconState preset fork))
    (read : ∀ x ∈ updates, ∀ i, (balanceAt x i : ℤ) - balanceAt split i =
      run.endAmount fun z w =>
        if (getCurrentEpoch z.state).toNat < (getCurrentEpoch x).toNat + 1 then
          keyEndMove i z w
        else 0)
    (adm disp cred : BeaconState preset fork → Finset ValidatorIndex) (w : ℤ) (kA kD kC : ℕ)
    (v : ValidatorIndex) (u : ℕ) (removed : Bool)
    (once : (eventPrices cred updates v).length ≤ 1)
    (classified : eventPrices cred updates v ≠ [] → removed = true) :
    w * ((balanceAt last v.toNat : ℤ) - ((balanceAt split v.toNat + u : ℕ) : ℤ)) +
        PinDeepGeneric.setTerm kA (balanceAt split v.toNat + u) (eventPrices adm updates v) +
        PinDeepGeneric.setTerm kD (balanceAt split v.toNat + u) (eventPrices disp updates v) +
        PinDeepGeneric.creditTerm kC (balanceAt split v.toNat + u) (eventPrices cred updates v)
          removed ≤
      run.endAmount (fun z z' =>
        let e := (getCurrentEpoch z.state).toNat
        ((if e < (getCurrentEpoch last).toNat then w else 0) +
            kC * PinJoint.bit (follows cred updates v e)) * keyRise v.toNat z z' +
          (-(if e < (getCurrentEpoch last).toNat then w else 0) +
            kA * PinJoint.bit (follows adm updates v e) +
            kD * PinJoint.bit (follows disp updates v e)) *
            keyFall v.toNat z z') +
        (-w + kA * PinJoint.bit (eventPrices adm updates v != []) +
          kD * PinJoint.bit (eventPrices disp updates v != []) -
          kC * PinJoint.bit removed) * u := by
  have sA := setTerm_le_ends run updates read adm kA v u
  have sD := setTerm_le_ends run updates read disp kD v u
  have cC := creditTerm_le_ends run updates read cred kC v u removed once classified
  -- The drift: the key's moves at the ends before the last state's epoch.
  have lastRead : (balanceAt last v.toNat : ℤ) - balanceAt split v.toNat =
      run.endAmount fun z z' =>
        if (getCurrentEpoch z.state).toNat < (getCurrentEpoch last).toNat then
          keyEndMove v.toNat z z'
        else 0 := by
    rw [run.endAmount_ite_lt_of_le _ _ le_rfl]
    exact run.effectiveAt_sub_eq_endAmount pq v.toNat
  -- The right side splits into its four parts.
  have parts : run.endAmount (fun z z' =>
        let e := (getCurrentEpoch z.state).toNat
        ((if e < (getCurrentEpoch last).toNat then w else 0) +
            kC * PinJoint.bit (follows cred updates v e)) * keyRise v.toNat z z' +
          (-(if e < (getCurrentEpoch last).toNat then w else 0) +
            kA * PinJoint.bit (follows adm updates v e) +
            kD * PinJoint.bit (follows disp updates v e)) *
            keyFall v.toNat z z') =
      w * run.endAmount (fun z z' =>
          if (getCurrentEpoch z.state).toNat < (getCurrentEpoch last).toNat then
            keyEndMove v.toNat z z'
          else 0) +
        kC * run.endAmount (fun z z' =>
          if follows cred updates v (getCurrentEpoch z.state).toNat then keyRise v.toNat z z'
          else 0) +
        kA * run.endAmount (fun z z' =>
          if follows adm updates v (getCurrentEpoch z.state).toNat then keyFall v.toNat z z'
          else 0) +
        kD * run.endAmount (fun z z' =>
          if follows disp updates v (getCurrentEpoch z.state).toNat then keyFall v.toNat z z'
          else 0) := by
    rw [← run.endAmount_const_mul, ← run.endAmount_const_mul, ← run.endAmount_const_mul,
      ← run.endAmount_const_mul, ← run.endAmount_add, ← run.endAmount_add,
      ← run.endAmount_add]
    congr 1
    funext z z'
    simp only [PinJoint.bit, keyEndMove, keyRise, keyFall]
    split_ifs <;> ring
  rw [parts]
  have dropBit : ∀ (b : Bool) (x : ℤ), (if b then x else 0) = PinJoint.bit b * x := fun b x => by
    cases b <;> simp [PinJoint.bit]
  have admBit : (if eventPrices adm updates v = [] then (0 : ℤ) else u) =
      PinJoint.bit (eventPrices adm updates v != []) * u := by
    by_cases h : eventPrices adm updates v = [] <;> simp [h, PinJoint.bit]
  have dispBit : (if eventPrices disp updates v = [] then (0 : ℤ) else u) =
      PinJoint.bit (eventPrices disp updates v != []) * u := by
    by_cases h : eventPrices disp updates v = [] <;> simp [h, PinJoint.bit]
  rw [admBit] at sA
  rw [dispBit] at sD
  rw [dropBit] at cC
  rw [← lastRead]
  push_cast
  nlinarith [sA, sD, cC]

/-! ## Where a branch's events sit among its ends -/

/-- **An event follows only the ends at least two epochs before the branch's last state.**

A branch's updates run from the split's epoch to two epochs before its last state's.

So an end of epoch `e` with an event still to come has `e + 2` at most the last state's epoch. -/
theorem follows_placed {pq : .pq ≤ fork} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates)
    (S : BeaconState preset fork → Finset ValidatorIndex) (v : ValidatorIndex) (e : ℕ)
    (later : follows S updates v e = true) :
    e + 2 ≤ (getCurrentEpoch last).toNat := by
  obtain ⟨x, member, hx⟩ := List.any_eq_true.mp later
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp member
  have epoch := branch.epoch_eq i h
  have lengthEq := branch.length_eq
  rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with m | m <;>
    rw [m] at lengthEq <;> omega

/-- A list has at most one element of a property when no two of its elements have it. -/
private theorem filter_length_le_one {α : Type} (P : α → Bool) :
    ∀ (l : List α), l.Pairwise (fun x y => ¬(P x = true ∧ P y = true)) →
      (l.filter P).length ≤ 1
  | [], _ => by simp
  | x :: rest, pairwise => by
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp pairwise
    by_cases px : P x = true
    · have empty : rest.filter P = [] := List.filter_eq_nil_iff.mpr fun y member py =>
        head y member ⟨px, by simpa using py⟩
      simp [px, empty]
    · simpa [List.filter_cons, px] using filter_length_le_one P rest tail

/-- **A branch credits a key at most once**, when the key is unslashed at the branch's end. -/
theorem credited_once (window : RingWindow preset) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
    (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates) (v : ValidatorIndex)
    (clean : (slashedFlagAt last v.toNat).getD false = false) :
    (eventPrices (creditedAt pq) updates v).length ≤ 1 := by
  unfold eventPrices
  rw [List.length_map]
  refine filter_length_le_one _ _ (List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_)
  rintro ⟨first, second⟩
  obtain ⟨read, left⟩ := Finset.mem_filter.mp (of_decide_eq_true first)
  have readJ := (Finset.mem_filter.mp (of_decide_eq_true second)).1
  exact branch.not_read_of_left window genesis pre i hi read left clean j hj lt readJ

/-! ## The reached memberships behind the per-end coefficients -/

/-- **The last update of a branch reads the last state's previous core.** -/
theorem read_last (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {pq : .pq ≤ fork} {g : ForkedBeaconState preset} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} (pre : Run config checks g ⟨fork, split⟩)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (i : ℕ) (h : i < updates.length) (lastIndex : i + 1 = updates.length) :
    updateRead pq updates[i] = coreSetAt last pq (getPreviousEpoch last) := by
  have lengthEq := branch.length_eq
  have prevNat := getPreviousEpoch_toNat last
  have farS := getCurrentEpoch_succ_lt_farFuture twoSlots split
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have lastLen : (getCurrentEpoch split).toNat + updates.length =
      (getCurrentEpoch last).toNat - 1 := by
    rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with e | e
    · rw [e] at lengthEq; omega
    · rw [e] at lengthEq; exact lengthEq
  cases i with
  | zero =>
    rw [branch.read_zero h]
    have nextNat : (getCurrentEpoch split + 1).toNat = (getCurrentEpoch split).toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [coreSetAt_congr pq (t := getPreviousEpoch last) (t' := getCurrentEpoch split + 1)
      (by rw [prevNat, nextNat]; omega)]
    exact (coreSetAt_kept window pq run (hi := (getCurrentEpoch last).toNat)
      (fun E lo hi => by rw [nextNat]; omega) le_rfl).symm
  | succ j =>
    rw [branch.read_succ j h]
    exact (branch.coreSetAt_eq_written_of_fresh window twoSlots pre j (by omega) _
      (by rw [prevNat]; omega) (by rw [prevNat]; omega)).symm

/-- **A key that a credit on branch A follows at an end is in neither of the call's later cores.**

It is in the call's previous core exactly when the credit is at A's last update.

Otherwise the end is at least three epochs before the call's. -/
theorem creditedA_facts (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {split pulled : BeaconState preset .pq}
    (toG : Run config checks g ⟨.pq, split⟩) (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (pq : .pq ≤ Fork.pq) {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split pulled updates) (v : ValidatorIndex)
    (clean : (slashedFlagAt pulled v.toNat).getD false = false) (E : ℕ)
    (credited : follows (creditedAt pq) updates v E = true) :
    v ∉ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
      v ∉ coreSetAt pulled pq (getCurrentEpoch pulled + 1) ∧
      (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled) ∨
        (v ∉ coreSetAt pulled pq (getPreviousEpoch pulled) ∧
          E + 3 ≤ (getCurrentEpoch pulled).toNat)) := by
  obtain ⟨x, member, hx⟩ := List.any_eq_true.mp credited
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp member
  have epoch := branch.epoch_eq i h
  have lengthEq := branch.length_eq
  have prevNat := getPreviousEpoch_toNat pulled
  have farP := getCurrentEpoch_succ_lt_farFuture twoSlots pulled
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have nextNat : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have lastLen : (getCurrentEpoch split).toNat + updates.length =
      (getCurrentEpoch pulled).toNat - 1 := by
    rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch pulled).toNat - 1) with e | e
    · rw [e] at lengthEq; omega
    · rw [e] at lengthEq; exact lengthEq
  have gone := fun t lo =>
    PinJointRun.not_mem_of_left window genesis toG runA pq branch i h hx.1 clean t lo
  refine ⟨gone _ (by omega), gone _ (by rw [nextNat]; omega), ?_⟩
  by_cases lastIndex : i + 1 = updates.length
  · left
    rw [← read_last window twoSlots toG runA branch i h lastIndex]
    exact (Finset.mem_filter.mp hx.1).1
  · right
    exact ⟨gone _ (by rw [prevNat]; omega), by omega⟩

/-! ## A deep branch run's keys at its ends -/

/-- **A deep branch run's keys, with their own rise and fall weights, at most its ends' parts.**

At an end of input `z`, the keys `up z` are those the caller's end bounds cover.

Their rises less their inflow are at most `restPart`.

Their falls less their due are at most `fallPart`.

A key outside `up z` with a positive fall weight there falls by at most its due.

Its whole rise goes to the inflow side.

Only keys with a positive weight are read, so a key with no positive weight needs no bound.

The weights are at most `αR` and `αF` of the end's offset from the split. -/
theorem deepEnds_le {split last fin : BeaconState preset .pq} {windowEnd : Epoch}
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    (U : Finset ValidatorIndex) (ρ φ : ValidatorIndex → ℕ → ℤ) (αR αF : ℕ → ℕ)
    (up : ForkedBeaconState preset → ValidatorIndex → Bool)
    (restPart fallPart : BeaconState preset .pq → ReserveParts → ℕ)
    (inflow due : ValidatorIndex → ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (ends : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
        (∀ V ⊆ U, (∀ v ∈ V, up ⟨.pq, z⟩ v = true) →
          ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat - inflow v ⟨.pq, z⟩ w) ≤
            restPart z (pinEndGainLoss config z fin windowEnd)) ∧
        (∀ C ⊆ U, (∀ v ∈ C, up ⟨.pq, z⟩ v = true) →
          ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat - due v ⟨.pq, z⟩ w) ≤
            fallPart z (pinEndGainLoss config z fin windowEnd)) ∧
        ∀ v ∈ U, (0 < φ v (getCurrentEpoch z).toNat → up ⟨.pq, z⟩ v = false →
            balanceAt z v.toNat ≤ effectiveAt w v.toNat + due v ⟨.pq, z⟩ w) ∧
          ρ v (getCurrentEpoch z).toNat ≤
            αR ((getCurrentEpoch z).toNat - (getCurrentEpoch split).toNat) ∧
          φ v (getCurrentEpoch z).toNat ≤
            αF ((getCurrentEpoch z).toNat - (getCurrentEpoch split).toNat)) :
    run.endAmount (fun z w => ∑ v ∈ U,
        (ρ v (getCurrentEpoch z.state).toNat * keyRise v.toNat z w +
          φ v (getCurrentEpoch z.state).toNat * keyFall v.toNat z w)) ≤
      ((PinBranchDrift.runEndPartWeightedAt config fin windowEnd restPart αR run +
        PinBranchDrift.runEndPartWeightedAt config fin windowEnd fallPart αF run : ℕ) : ℤ) +
        run.endAmount (fun z w => ∑ v ∈ U, max (ρ v (getCurrentEpoch z.state).toNat) 0 *
          ((inflow v z w : ℤ) + (if up z v = false then keyRise v.toNat z w else 0))) +
        run.endAmount (fun z w => ∑ v ∈ U, max (φ v (getCurrentEpoch z.state).toNat) 0 *
          (due v z w : ℤ)) := by
  let off := fun z : ForkedBeaconState preset =>
    (getCurrentEpoch z.state).toNat - (getCurrentEpoch split).toNat
  let ep := fun z : ForkedBeaconState preset => (getCurrentEpoch z.state).toNat
  let partOf := fun (p : BeaconState preset .pq → ReserveParts → ℕ)
      (z : ForkedBeaconState preset) =>
    if same : z.fork = .pq then
      p (cast (congrArg (BeaconState preset) same) z.state)
        (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) z.state) fin windowEnd)
    else 0
  let rise := fun (v : ValidatorIndex) (z w : ForkedBeaconState preset) =>
    effectiveAt w v.toNat - effectiveAt z v.toNat
  let fall := fun (v : ValidatorIndex) (z w : ForkedBeaconState preset) =>
    effectiveAt z v.toNat - effectiveAt w v.toNat
  -- The inflow side of a rise: its inflow for a covered key, its whole rise otherwise.
  let aIn := fun v (z w : ForkedBeaconState preset) =>
    if up z v = true then min (inflow v z w) (rise v z w) else rise v z w
  let dIn := fun v (z w : ForkedBeaconState preset) => min (due v z w) (fall v z w)
  have bound := run.endAmount_keys_le U (fun v z => decide (0 < ρ v (ep z)))
    (fun v z => decide (0 < φ v (ep z))) (fun v z => ρ v (ep z)) (fun v z => φ v (ep z)) aIn
    (fun v z w => rise v z w - aIn v z w) (fun v z w => fall v z w - dIn v z w)
    (fun z => αR (off z)) (fun z => αF (off z)) (partOf restPart) (partOf fallPart)
    (fun z w computed member crossing => by
      have zPq : z.fork = .pq := PinBranchDrift.eq_pq_of_le
        (fork_le_of_chainSteps (Run.contains_split run _ member).choose.chainSteps)
      obtain ⟨zf, zs⟩ := z
      dsimp only at zPq
      subst zPq
      obtain ⟨riseH, fallH, keys⟩ := ends zs w computed member crossing
      refine ⟨?_, ?_, fun v inside _ => (keys v inside).2.1, fun v _ h => by
          simpa using h, fun v inside _ => (keys v inside).2.2, fun v _ h => by simpa using h⟩
      · -- A selected riser's rest is in `up`'s rise bound; outside `up` its rest is `0`.
        have split : ∑ v ∈ U, (rise v ⟨.pq, zs⟩ w - aIn v ⟨.pq, zs⟩ w) =
            ∑ v ∈ U.filter (fun v => up ⟨.pq, zs⟩ v = true),
              (effectiveAt w v.toNat - balanceAt zs v.toNat - inflow v ⟨.pq, zs⟩ w) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h : up ⟨.pq, zs⟩ v = true
          · simp only [aIn, rise, h, ↓reduceIte, effectiveAt, balanceAt]
            omega
          · simp [aIn, h]
        simp only [partOf, ↓reduceDIte]
        refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
        rw [split]
        exact riseH _ (Finset.filter_subset _ _) fun v member => (Finset.mem_filter.mp member).2
      · -- A selected faller in `up` is in its fall bound; outside `up` its fall is its due.
        have pointwise : ∑ v ∈ U with decide (0 < φ v (ep ⟨.pq, zs⟩)) = true,
            (fall v ⟨.pq, zs⟩ w - dIn v ⟨.pq, zs⟩ w) ≤
            ∑ v ∈ U.filter (fun v => up ⟨.pq, zs⟩ v = true),
              (balanceAt zs v.toNat - effectiveAt w v.toNat - due v ⟨.pq, zs⟩ w) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun v inside => ?_
          by_cases pos : 0 < φ v (ep ⟨.pq, zs⟩)
          · by_cases h : up ⟨.pq, zs⟩ v = true
            · simp only [decide_eq_true pos, h, ↓reduceIte, dIn, fall, effectiveAt, balanceAt]
              omega
            · have within := (keys v inside).1 pos (by simpa using h)
              simp only [decide_eq_true pos, h, ↓reduceIte, Bool.false_eq_true, dIn, fall]
              simp only [effectiveAt, balanceAt] at within ⊢
              omega
          · simp only [decide_eq_false pos, Bool.false_eq_true, ↓reduceIte]
            exact Nat.zero_le _
        simp only [partOf, ↓reduceDIte]
        exact pointwise.trans
          (fallH _ (Finset.filter_subset _ _) fun v member => (Finset.mem_filter.mp member).2))
  -- The left side: each rise is its inflow side and the rest, each fall its due and the rest.
  have lhs : run.endAmount (fun z w => ∑ v ∈ U,
      (ρ v (ep z) * keyRise v.toNat z w + φ v (ep z) * keyFall v.toNat z w)) =
      run.endAmount (fun z w => ∑ v ∈ U, (ρ v (ep z) *
        ((aIn v z w + (rise v z w - aIn v z w) : ℕ) : ℤ) +
          φ v (ep z) * ((fall v z w - dIn v z w : ℕ) : ℤ))) +
        run.endAmount (fun z w => ∑ v ∈ U, φ v (ep z) * (dIn v z w : ℤ)) := by
    rw [← Run.endAmount_add]
    congr 1
    funext z w
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have aLe : aIn v z w ≤ rise v z w := by
      simp only [aIn]; split
      · exact Nat.min_le_right _ _
      · exact le_rfl
    have dLe : dIn v z w ≤ fall v z w := Nat.min_le_right _ _
    rw [Nat.add_sub_cancel' aLe]
    simp only [keyRise, keyFall, rise, fall] at dLe ⊢
    push_cast [Nat.cast_sub dLe]
    ring
  have inflowLe : run.endAmount (fun z w => ∑ k ∈ U, max (ρ k (ep z)) 0 * (aIn k z w : ℤ)) ≤
      run.endAmount (fun z w => ∑ v ∈ U, max (ρ v (getCurrentEpoch z.state).toNat) 0 *
        ((inflow v z w : ℤ) + (if up z v = false then keyRise v.toNat z w else 0))) :=
    run.endAmount_mono_of_le _ _ fun z w => Finset.sum_le_sum fun k _ => by
      refine Int.mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
      by_cases h : up z k = true
      · simp only [aIn, h, ↓reduceIte, Bool.true_eq_false]
        have := Nat.min_le_left (inflow k z w) (rise k z w)
        omega
      · simp only [aIn, h, Bool.false_eq_true, ↓reduceIte, keyRise, rise]
        have := Int.natCast_nonneg (inflow k z w)
        omega
  have dueLe : run.endAmount (fun z w => ∑ v ∈ U, φ v (ep z) * (dIn v z w : ℤ)) ≤
      run.endAmount (fun z w => ∑ v ∈ U, max (φ v (getCurrentEpoch z.state).toNat) 0 *
        (due v z w : ℤ)) :=
    run.endAmount_mono_of_le _ _ fun z w => Finset.sum_le_sum fun v _ => by
      have d0 := Int.natCast_nonneg (dIn v z w)
      have dLe : (dIn v z w : ℤ) ≤ due v z w := by exact_mod_cast Nat.min_le_left _ _
      calc φ v (ep z) * (dIn v z w : ℤ) ≤ max (φ v (ep z)) 0 * (dIn v z w : ℤ) :=
            Int.mul_le_mul_of_nonneg_right (le_max_left _ _) d0
        _ ≤ max (φ v (ep z)) 0 * (due v z w : ℤ) :=
            Int.mul_le_mul_of_nonneg_left dLe (le_max_right _ _)
  have rhs : run.endAmount (fun z _ => ((αR (off z) : ℕ) : ℤ) * (partOf restPart z : ℕ) +
      ((αF (off z) : ℕ) : ℤ) * (partOf fallPart z : ℕ)) =
      ((PinBranchDrift.runEndPartWeightedAt config fin windowEnd restPart αR run : ℕ) : ℤ) +
        ((PinBranchDrift.runEndPartWeightedAt config fin windowEnd fallPart αF run : ℕ) : ℤ) := by
    rw [PinBranchDrift.runEndPartWeightedAt_eq_endAmount,
      PinBranchDrift.runEndPartWeightedAt_eq_endAmount, ← Run.endAmount_add]
    congr 1
    funext z _
    simp only [partOf]
    split <;> push_cast <;> ring
  rw [rhs] at bound
  change run.endAmount (fun z w => ∑ v ∈ U,
      (ρ v (ep z) * keyRise v.toNat z w + φ v (ep z) * keyFall v.toNat z w)) ≤ _
  rw [lhs]
  rw [Nat.cast_add]
  linarith

/-! ## The per-end weights of a deep branch, on reached memberships -/

/-- **A's rise weight at an end of epoch `E` is within `riseA_at`'s bound.**

Its drift weight counts before the call's epoch.

Its credit weight `3` counts while a credit follows. -/
theorem deepRiseA_le (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {split pulled : BeaconState preset .pq}
    (toG : Run config checks g ⟨.pq, split⟩) (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (pq : .pq ≤ Fork.pq) {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled)) (v : ValidatorIndex)
    (d E : ℕ)
    (clean : follows (creditedAt pq) updates v E = true →
      (slashedFlagAt pulled v.toNat).getD false = false)
    (deep : (getCurrentEpoch pulled).toNat + 2 ≤ d + (getCurrentEpoch split).toNat)
    (low : (getCurrentEpoch split).toNat ≤ E) :
    (if E < (getCurrentEpoch pulled).toNat then PinJointRun.wA pq pulled voters v else 0) +
        (3 : ℕ) * PinJoint.bit (follows (creditedAt pq) updates v E) ≤
      ((2 + PinDeepGeneric.riseExtraA d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) := by
  set e := E - (getCurrentEpoch split).toNat
  have inCur : (!decide (v ∈ voters) ||
      decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled))) = true := by
    by_cases h : v ∈ voters
    · simp [h, voting h]
    · simp [h]
  cases credited : follows (creditedAt pq) updates v E
  · -- No credit follows: only the drift weight, at most `2`.
    have bound := PinDeepGeneric.riseA_at d e
      (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)))
      (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)))
      (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1))) (decide (v ∈ voters))
      false false inCur rfl rfl rfl (by simp)
    simp only [PinJoint.bit, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at bound ⊢
    push_cast at bound ⊢
    split
    · exact bound
    · have : (0 : ℤ) ≤ (PinDeepGeneric.riseExtraA d e : ℤ) := Int.natCast_nonneg _
      omega
  · obtain ⟨notCur, notNext, prev⟩ :=
      creditedA_facts window twoSlots genesis toG runA pq branch v (clean credited) E credited
    have placedE := follows_placed branch (creditedAt pq) v E credited
    have voterOut : v ∉ voters := fun h => notCur (voting h)
    rcases prev with inPrev | ⟨notPrev, early⟩
    · have bound := PinDeepGeneric.riseA_at d e true false false false true true rfl rfl rfl rfl
        (by simp)
      simp only [PinJoint.bit, ↓reduceIte] at bound ⊢
      simp only [PinJointRun.wA, inPrev, notCur, notNext, voterOut, decide_true, decide_false,
        show E < (getCurrentEpoch pulled).toNat by omega, ↓reduceIte]
      push_cast at bound ⊢
      linarith
    · have bound := PinDeepGeneric.riseA_at d e false false false false true false rfl rfl rfl rfl
        (fun _ => by omega)
      simp only [PinJoint.bit, ↓reduceIte] at bound ⊢
      simp only [PinJointRun.wA, notPrev, notCur, notNext, voterOut, decide_false,
        show E < (getCurrentEpoch pulled).toNat by omega, ↓reduceIte]
      push_cast at bound ⊢
      linarith

/-- **A's fall weight at an end of epoch `E` is within `fallA_at`'s bound.**

Its drift weight's negation counts before the call's epoch.

The admission weight `2` and the displacement weight `1` count while such an event follows. -/
theorem deepFallA_le {split pulled : BeaconState preset .pq} (pq : .pq ≤ Fork.pq)
    {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled)) (v : ValidatorIndex)
    (d E : ℕ) (deep : (getCurrentEpoch pulled).toNat + 2 ≤ d + (getCurrentEpoch split).toNat)
    (low : (getCurrentEpoch split).toNat ≤ E) :
    -(if E < (getCurrentEpoch pulled).toNat then PinJointRun.wA pq pulled voters v else 0) +
        (2 : ℕ) * PinJoint.bit
          (follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E) +
        (1 : ℕ) * PinJoint.bit (follows (updateDisplaced config pq) updates v E) ≤
      ((4 + PinDeepGeneric.fallExtraA d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) := by
  set e := E - (getCurrentEpoch split).toNat
  set b1 := follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E
  set b2 := follows (updateDisplaced config pq) updates v E
  have inCur : (!decide (v ∈ voters) ||
      decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled))) = true := by
    by_cases h : v ∈ voters
    · simp [h, voting h]
    · simp [h]
  have bound := PinDeepGeneric.fallA_at d e
    (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)))
    (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)))
    (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1))) (decide (v ∈ voters))
    (b1 || b2) inCur (fun h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · have := follows_placed branch _ v E h; omega
      · have := follows_placed branch _ v E h; omega)
  have extra : (0 : ℤ) ≤ (PinDeepGeneric.fallExtraA d e : ℤ) := Int.natCast_nonneg _
  by_cases lt : E < (getCurrentEpoch pulled).toNat
  · simp only [lt, ↓reduceIte]
    simp only [PinJointRun.wA]
    cases h1 : b1 <;> cases h2 : b2 <;> simp only [h1, h2, PinJoint.bit, Bool.or_self,
      Bool.or_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at bound ⊢ <;>
      push_cast at bound ⊢ <;> linarith
  · have f1 : b1 = false := by
      cases h : b1
      · rfl
      · have := follows_placed branch _ v E h; omega
    have f2 : b2 = false := by
      cases h : b2
      · rfl
      · have := follows_placed branch _ v E h; omega
    simp only [lt, ↓reduceIte, f1, f2, PinJoint.bit, Bool.false_eq_true]
    push_cast
    linarith

/-- **B's rise weight at an end of epoch `E` is within `riseB_at`'s bound.** -/
theorem deepRiseB_le {split pulled counted : BeaconState preset .pq} (pq : .pq ≤ Fork.pq)
    {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split counted updates)
    (voters : Finset ValidatorIndex) (v : ValidatorIndex) (d E : ℕ)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (deep : (getCurrentEpoch pulled).toNat + 2 ≤ d + (getCurrentEpoch split).toNat)
    (low : (getCurrentEpoch split).toNat ≤ E) :
    (if E < (getCurrentEpoch counted).toNat then PinJointRun.wB pq counted voters v else 0) +
        (3 : ℕ) * PinJoint.bit (follows (creditedAt pq) updates v E) ≤
      ((3 + PinDeepGeneric.riseExtraB d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) := by
  set e := E - (getCurrentEpoch split).toNat
  set cr := follows (creditedAt pq) updates v E
  have extra : (0 : ℤ) ≤ (PinDeepGeneric.riseExtraB d e : ℤ) := Int.natCast_nonneg _
  have bound := PinDeepGeneric.riseB_at d e (decide (v ∈ quorumVoters counted \ voters))
    (decide (v ∈ coreSetAt counted pq (getCurrentEpoch counted))) cr
    (fun h => by have := follows_placed branch _ v E h; omega)
  by_cases lt : E < (getCurrentEpoch counted).toNat
  · simp only [lt, ↓reduceIte, PinJointRun.wB]
    push_cast at bound ⊢
    linarith
  · have f : cr = false := by
      cases h : cr
      · rfl
      · have := follows_placed branch _ v E h; omega
    simp only [lt, ↓reduceIte, f, PinJoint.bit, Bool.false_eq_true]
    push_cast
    linarith

/-- **B's fall weight at an end of epoch `E` is within `fallB_at`'s bound.**

B's admission weight is `1` and its displacement weight `2`. -/
theorem deepFallB_le {split pulled counted : BeaconState preset .pq} (pq : .pq ≤ Fork.pq)
    {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split counted updates)
    (voters : Finset ValidatorIndex) (v : ValidatorIndex) (d E : ℕ)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (deep : (getCurrentEpoch pulled).toNat + 2 ≤ d + (getCurrentEpoch split).toNat)
    (low : (getCurrentEpoch split).toNat ≤ E) :
    -(if E < (getCurrentEpoch counted).toNat then PinJointRun.wB pq counted voters v else 0) +
        (1 : ℕ) * PinJoint.bit
          (follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E) +
        (2 : ℕ) * PinJoint.bit (follows (updateDisplaced config pq) updates v E) ≤
      ((2 + PinDeepGeneric.fallExtraB d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) := by
  set e := E - (getCurrentEpoch split).toNat
  set b1 := follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E
  set b2 := follows (updateDisplaced config pq) updates v E
  have extra : (0 : ℤ) ≤ (PinDeepGeneric.fallExtraB d e : ℤ) := Int.natCast_nonneg _
  have bound := PinDeepGeneric.fallB_at d e (decide (v ∈ quorumVoters counted \ voters))
    (decide (v ∈ coreSetAt counted pq (getCurrentEpoch counted))) (b1 || b2) (fun h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · have := follows_placed branch _ v E h; omega
      · have := follows_placed branch _ v E h; omega)
  by_cases lt : E < (getCurrentEpoch counted).toNat
  · simp only [lt, ↓reduceIte, PinJointRun.wB]
    cases h1 : b1 <;> cases h2 : b2 <;> simp only [h1, h2, PinJoint.bit, Bool.or_self,
      Bool.or_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at bound ⊢ <;>
      push_cast at bound ⊢ <;> linarith
  · have f1 : b1 = false := by
      cases h : b1
      · rfl
      · have := follows_placed branch _ v E h; omega
    have f2 : b2 = false := by
      cases h : b2
      · rfl
      · have := follows_placed branch _ v E h; omega
    simp only [lt, ↓reduceIte, f1, f2, PinJoint.bit, Bool.false_eq_true]
    push_cast
    linarith

/-! ## The falls at a branch's last update -/

/-- A's fall extra at its end `c + e`, at depth `d`, indexed by the depth.

It is `3` before the latest possible offset of A's last update's end, `d - 4`, and `1` there.

A's last update writes the call's current core, so a key it admits is in that core.

A key it displaces is in the call's previous core only.

So the last update's end permits `1`; a shorter branch's last update has no event at `d - 4`. -/
def fallLastA (d e : ℕ) : ℕ := if e + 4 < d then 3 else if e + 4 = d then 1 else 0

/-- B's fall extra at its end `c + e`, at depth `d`, indexed by the depth.

It is `3` before the latest possible offset of B's last update's end, `d - 3`, and `1` there.

B's last update writes the counted state's current core, so that end permits `1`.

At depth 5 the table is `[3, 3, 1, 0]`. -/
def fallLastB (d e : ℕ) : ℕ := if e + 3 < d then 3 else if e + 3 = d then 1 else 0

/-- At A's last update, an admission and a displacement weigh at most `4 + 1` with the drift. -/
theorem fallA_last : ∀ prev cur next voter adm disp : Bool,
    (!voter || cur) = true → (!adm || cur) = true → (!disp || (prev && !cur)) = true →
    -PinJoint.weightA prev cur next voter + 2 * PinJoint.bit adm + 1 * PinJoint.bit disp ≤
      4 + 1 := by
  decide

/-- At B's last update, an admission and a displacement weigh at most `2 + 1` with the drift. -/
theorem fallB_last : ∀ other counted adm disp : Bool,
    (!adm || counted) = true → (!disp || !counted) = true →
    -PinJoint.weightB other counted + 1 * PinJoint.bit adm + 2 * PinJoint.bit disp ≤ 2 + 1 := by
  decide

/-- A key's event after an end two epochs before the branch's last state is at the last update.
-/
theorem follows_last {pq : .pq ≤ fork} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates)
    (S : BeaconState preset fork → Finset ValidatorIndex) (v : ValidatorIndex) (E : ℕ)
    (later : follows S updates v E = true) (close : (getCurrentEpoch last).toNat ≤ E + 2) :
    ∃ i, ∃ h : i < updates.length, i + 1 = updates.length ∧ v ∈ S updates[i] := by
  obtain ⟨x, member, hx⟩ := List.any_eq_true.mp later
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp member
  have epoch := branch.epoch_eq i h
  have lengthEq := branch.length_eq
  refine ⟨i, h, ?_, hx.1⟩
  rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with m | m <;>
    rw [m] at lengthEq <;> omega

/-- **The falls extra at depth `d ≥ 5`, with each branch's last update: `6 * d - 19`.** -/
theorem fallsLast_eq (d : ℕ) (deep : 5 ≤ d) :
    ∑ e ∈ Finset.range (d - 2), fallLastA d e + ∑ e ∈ Finset.range (d - 1), fallLastB d e =
      6 * d - 19 := by
  have generic := PinDeepGeneric.fallsExtra_eq d deep
  have a : ∀ e, fallLastA d e + 2 * (if e = d - 4 then 1 else 0) = PinDeepGeneric.fallExtraA d e :=
    fun e => by unfold fallLastA PinDeepGeneric.fallExtraA; split_ifs <;> omega
  have b : ∀ e, fallLastB d e + 2 * (if e = d - 3 then 1 else 0) = PinDeepGeneric.fallExtraB d e :=
    fun e => by unfold fallLastB PinDeepGeneric.fallExtraB; split_ifs <;> omega
  have sa : ∑ e ∈ Finset.range (d - 2), fallLastA d e + 2 =
      ∑ e ∈ Finset.range (d - 2), PinDeepGeneric.fallExtraA d e := by
    rw [← Finset.sum_congr rfl fun e _ => a e, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' (Finset.range (d - 2)) (d - 4) (fun _ => 1)]
    simp [show d - 4 < d - 2 by omega]
  have sb : ∑ e ∈ Finset.range (d - 1), fallLastB d e + 2 =
      ∑ e ∈ Finset.range (d - 1), PinDeepGeneric.fallExtraB d e := by
    rw [← Finset.sum_congr rfl fun e _ => b e, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' (Finset.range (d - 1)) (d - 3) (fun _ => 1)]
    simp [show d - 3 < d - 1 by omega]
  omega

/-- The falls extra with each branch's last update is within the deep allowance's `pinDeepFalls`.
-/
theorem fallsLast_le (d : ℕ) (deep : 5 ≤ d) :
    ∑ e ∈ Finset.range (d - 2), fallLastA d e + ∑ e ∈ Finset.range (d - 1), fallLastB d e ≤
      pinDeepFalls d := by
  rw [fallsLast_eq d deep]
  unfold pinDeepFalls
  split <;> omega

/-- **A branch's last update reads the last state's previous core and writes its current core.** -/
theorem last_cores (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {pq : .pq ≤ fork} {g : ForkedBeaconState preset} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} (pre : Run config checks g ⟨fork, split⟩)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (i : ℕ) (h : i < updates.length) (lastIndex : i + 1 = updates.length) :
    updateWritten config pq updates[i] = coreSetAt last pq (getCurrentEpoch last) ∧
      updateRead pq updates[i] = coreSetAt last pq (getPreviousEpoch last) := by
  have lengthEq := branch.length_eq
  have lastLen : (getCurrentEpoch split).toNat + updates.length =
      (getCurrentEpoch last).toNat - 1 := by
    rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with e | e
    · rw [e] at lengthEq; omega
    · rw [e] at lengthEq; exact lengthEq
  refine ⟨(branch.coreSetAt_eq_written_of_fresh window twoSlots pre i h _ (by omega)
    (by omega)).symm, read_last window twoSlots pre run branch i h lastIndex⟩

/-- **A's fall weight at an end of epoch `E` is within `4 + fallLastA d e`.** -/
theorem deepFallALast_le (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g : ForkedBeaconState preset}
    {split pulled : BeaconState preset .pq} (toG : Run config checks g ⟨.pq, split⟩)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩) (pq : .pq ≤ Fork.pq)
    {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled)) (v : ValidatorIndex)
    (d E : ℕ) (deep : (getCurrentEpoch pulled).toNat + 2 ≤ d + (getCurrentEpoch split).toNat)
    (low : (getCurrentEpoch split).toNat ≤ E) :
    -(if E < (getCurrentEpoch pulled).toNat then PinJointRun.wA pq pulled voters v else 0) +
        (2 : ℕ) * PinJoint.bit
          (follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E) +
        (1 : ℕ) * PinJoint.bit (follows (updateDisplaced config pq) updates v E) ≤
      ((4 + fallLastA d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) := by
  by_cases early : E - (getCurrentEpoch split).toNat + 4 < d
  · have bound := deepFallA_le pq branch voters voting v d E deep low
    have same : PinDeepGeneric.fallExtraA d (E - (getCurrentEpoch split).toNat) =
        fallLastA d (E - (getCurrentEpoch split).toNat) := by
      unfold PinDeepGeneric.fallExtraA fallLastA; split_ifs <;> omega
    rwa [same] at bound
  set b1 := follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E
  set b2 := follows (updateDisplaced config pq) updates v E
  have inCur : (!decide (v ∈ voters) ||
      decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled))) = true := by
    by_cases h : v ∈ voters
    · simp [h, voting h]
    · simp [h]
  have extra : (0 : ℤ) ≤ (fallLastA d (E - (getCurrentEpoch split).toNat) : ℤ) :=
    Int.natCast_nonneg _
  by_cases quiet : b1 = false ∧ b2 = false
  · obtain ⟨f1, f2⟩ := quiet
    have drift := PinDeepGeneric.fallA_le
      (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)))
      (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)))
      (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1))) (decide (v ∈ voters))
      false inCur
    simp only [f1, f2, PinJoint.bit, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      at drift ⊢
    split
    · simp only [PinJointRun.wA]; push_cast; linarith
    · push_cast; linarith
  -- An event follows, so the end is the last update's, two epochs before the call's.
  have placed : E + 2 = (getCurrentEpoch pulled).toNat := by
    rcases Bool.eq_false_or_eq_true b1 with h | h <;> rcases Bool.eq_false_or_eq_true b2 with k | k
    · have := follows_placed branch _ v E h; omega
    · have := follows_placed branch _ v E h; omega
    · have := follows_placed branch _ v E k; omega
    · exact absurd ⟨h, k⟩ quiet
  have lastExtra : fallLastA d (E - (getCurrentEpoch split).toNat) = 1 := by
    unfold fallLastA; split_ifs <;> omega
  have admIn : b1 = true → v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) := fun h => by
    obtain ⟨i, hi, lastIndex, inS⟩ := follows_last branch _ v E h (by omega)
    obtain ⟨written, -⟩ := last_cores window twoSlots toG runA branch i hi lastIndex
    rw [← written]; exact (Finset.mem_sdiff.mp inS).1
  have dispIn : b2 = true → v ∈ coreSetAt pulled pq (getPreviousEpoch pulled) ∧
      v ∉ coreSetAt pulled pq (getCurrentEpoch pulled) := fun h => by
    obtain ⟨i, hi, lastIndex, inS⟩ := follows_last branch _ v E h (by omega)
    obtain ⟨written, read⟩ := last_cores window twoSlots toG runA branch i hi lastIndex
    obtain ⟨inRead, notWritten, -⟩ := Finset.mem_filter.mp inS
    rw [← written, ← read]
    exact ⟨inRead, notWritten⟩
  have bound := fallA_last (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)))
    (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)))
    (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1))) (decide (v ∈ voters)) b1 b2
    inCur (by cases h : b1 <;> simp [admIn, h])
    (by
      cases h : b2
      · simp
      · simp [(dispIn h).1, (dispIn h).2])
  rw [lastExtra]
  simp only [show E < (getCurrentEpoch pulled).toNat by omega, ↓reduceIte, PinJointRun.wA]
  push_cast
  linarith

/-- **B's fall weight at an end of epoch `E` is within `2 + fallLastB d e`.** -/
theorem deepFallBLast_le (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g : ForkedBeaconState preset}
    {split pulled counted : BeaconState preset .pq} (toG : Run config checks g ⟨.pq, split⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩) (pq : .pq ≤ Fork.pq)
    {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split counted updates)
    (voters : Finset ValidatorIndex) (v : ValidatorIndex) (d E : ℕ)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (deep : (getCurrentEpoch pulled).toNat + 2 ≤ d + (getCurrentEpoch split).toNat)
    (low : (getCurrentEpoch split).toNat ≤ E) :
    -(if E < (getCurrentEpoch counted).toNat then PinJointRun.wB pq counted voters v else 0) +
        (1 : ℕ) * PinJoint.bit
          (follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E) +
        (2 : ℕ) * PinJoint.bit (follows (updateDisplaced config pq) updates v E) ≤
      ((2 + fallLastB d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) := by
  by_cases early : E - (getCurrentEpoch split).toNat + 3 < d
  · have bound := deepFallB_le (pulled := pulled) pq branch voters v d E near deep low
    have same : PinDeepGeneric.fallExtraB d (E - (getCurrentEpoch split).toNat) =
        fallLastB d (E - (getCurrentEpoch split).toNat) := by
      unfold PinDeepGeneric.fallExtraB fallLastB; split_ifs <;> omega
    rwa [same] at bound
  set b1 := follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E
  set b2 := follows (updateDisplaced config pq) updates v E
  have extra : (0 : ℤ) ≤ (fallLastB d (E - (getCurrentEpoch split).toNat) : ℤ) :=
    Int.natCast_nonneg _
  by_cases quiet : b1 = false ∧ b2 = false
  · obtain ⟨f1, f2⟩ := quiet
    have drift := PinDeepGeneric.fallB_le (decide (v ∈ quorumVoters counted \ voters))
      (decide (v ∈ coreSetAt counted pq (getCurrentEpoch counted))) false
    simp only [f1, f2, PinJoint.bit, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      at drift ⊢
    split
    · simp only [PinJointRun.wB]; push_cast; linarith
    · push_cast; linarith
  have placed : E + 2 = (getCurrentEpoch counted).toNat := by
    rcases Bool.eq_false_or_eq_true b1 with h | h <;> rcases Bool.eq_false_or_eq_true b2 with k | k
    · have := follows_placed branch _ v E h; omega
    · have := follows_placed branch _ v E h; omega
    · have := follows_placed branch _ v E k; omega
    · exact absurd ⟨h, k⟩ quiet
  have lastExtra : fallLastB d (E - (getCurrentEpoch split).toNat) = 1 := by
    unfold fallLastB; split_ifs <;> omega
  have admIn : b1 = true → v ∈ coreSetAt counted pq (getCurrentEpoch counted) := fun h => by
    obtain ⟨i, hi, lastIndex, inS⟩ := follows_last branch _ v E h (by omega)
    obtain ⟨written, -⟩ := last_cores window twoSlots toG runB branch i hi lastIndex
    rw [← written]; exact (Finset.mem_sdiff.mp inS).1
  have dispOut : b2 = true → v ∉ coreSetAt counted pq (getCurrentEpoch counted) := fun h => by
    obtain ⟨i, hi, lastIndex, inS⟩ := follows_last branch _ v E h (by omega)
    obtain ⟨written, -⟩ := last_cores window twoSlots toG runB branch i hi lastIndex
    rw [← written]; exact (Finset.mem_filter.mp inS).2.1
  have bound := fallB_last (decide (v ∈ quorumVoters counted \ voters))
    (decide (v ∈ coreSetAt counted pq (getCurrentEpoch counted))) b1 b2
    (by cases h : b1 <;> simp [admIn, h])
    (by
      cases h : b2
      · simp
      · simp [dispOut h])
  rw [lastExtra]
  simp only [show E < (getCurrentEpoch counted).toNat by omega, ↓reduceIte, PinJointRun.wB]
  push_cast
  linarith

end EthLib.Consensus.Models.Network.PinDeepKeyPath
