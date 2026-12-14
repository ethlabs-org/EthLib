module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyEnds
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointCoefficients

/-!
# The PQ pin's ledger bridge, key by key

`pinLedgerBridge` prices each set of a branch's core updates once, at the pin's price.

It subtracts each update's own prices, at the update's input.

This file splits it into one term per key, as the drift already splits (`drift_eq_sum_keys`).

A key's term holds one entry per event: the pin's price less the event's.

A credit's entry is the reverse.

A union of sets prices a key at most once, so the split is an upper bound.

A branch credits a key at most once, so the removed set pays each credit.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinJointKeys

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The keys whose departure an update credits: members of its read core that left the candidates.
-/
def creditedAt (pq : .pq ≤ fork) (u : BeaconState preset fork) : Finset ValidatorIndex :=
  (updateRead pq u).filter fun v => leftCandidates u (getCurrentEpoch u + 2) v = true

/-- An update's departure credits are the stake of the keys it credits, at its input. -/
theorem departedAt_eq (pq : .pq ≤ fork) (u : BeaconState preset fork) :
    coreDepartedSlashedAt pq u + coreDepartedUnslashedAt pq u =
      stake (effectiveBalanceNat u) (creditedAt pq u) := by
  simp only [coreDepartedSlashedAt, coreDepartedUnslashedAt, creditedAt, stake,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases leftCandidates u (getCurrentEpoch u + 2) v <;> cases slashedIn u v <;> simp

/-- A list of updates' departure credits, as the sum of each update's credited stake. -/
theorem coreDepartedSum_eq (pq : .pq ≤ fork) (updates : List (BeaconState preset fork)) :
    coreDepartedSum pq updates =
      (updates.map fun u => stake (effectiveBalanceNat u) (creditedAt pq u)).sum := by
  induction updates with
  | nil => rfl
  | cons u rest ih =>
    simp only [coreDepartedSum, coreDepartedSlashedSum, coreDepartedUnslashedSum, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [← departedAt_eq, ← ih]
    omega

/-- The union over a list of updates of one set per update. -/
def unionOf (S : BeaconState preset fork → Finset ValidatorIndex) :
    List (BeaconState preset fork) → Finset ValidatorIndex
  | [] => ∅
  | u :: rest => S u ∪ unionOf S rest

/-- The admitted set is the union of each update's admissions. -/
theorem coreAdmittedSet_eq_unionOf (pq : .pq ≤ fork) (updates : List (BeaconState preset fork)) :
    coreAdmittedSet config pq updates =
      unionOf (fun u => updateWritten config pq u \ updateRead pq u) updates := by
  induction updates with
  | nil => rfl
  | cons u rest ih => simp only [coreAdmittedSet, unionOf, ih]

/-- The displaced set is the union of each update's displacements. -/
theorem coreDisplacedSet_eq_unionOf (pq : .pq ≤ fork) (updates : List (BeaconState preset fork)) :
    coreDisplacedSet config pq updates = unionOf (updateDisplaced config pq) updates := by
  induction updates with
  | nil => rfl
  | cons u rest ih => simp only [coreDisplacedSet, unionOf, ih]

/-- One key's events of one kind on a branch: an amount for each update whose set holds the key. -/
def eventSum (S : BeaconState preset fork → Finset ValidatorIndex)
    (f : BeaconState preset fork → ValidatorIndex → ℤ) (updates : List (BeaconState preset fork))
    (v : ValidatorIndex) : ℤ :=
  (updates.map fun u => if v ∈ S u then f u v else 0).sum

/-- A set's stake is the sum over a larger set of the selected keys' weights. -/
private theorem stake_eq_sum_ite (w : ValidatorIndex → ℕ) {S U : Finset ValidatorIndex}
    (sub : S ⊆ U) : (stake w S : ℤ) = ∑ v ∈ U, if v ∈ S then (w v : ℤ) else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr sub]
  simp [stake]

/-- **A set's price less its events' prices is at most each key's events, summed.**

The set is the union of one set per update and prices each key once, at `price`.

The events price the key at each update whose set holds it, at the update's input. -/
theorem spend_le (S : BeaconState preset fork → Finset ValidatorIndex)
    (price : ValidatorIndex → ℕ) (updates : List (BeaconState preset fork))
    (U : Finset ValidatorIndex) (inside : ∀ u ∈ updates, S u ⊆ U) :
    (stake price (unionOf S updates) : ℤ) -
        ((updates.map fun u => stake (effectiveBalanceNat u) (S u)).sum : ℕ) ≤
      ∑ v ∈ U, eventSum S (fun u v => (price v : ℤ) - effectiveBalanceNat u v) updates v := by
  induction updates with
  | nil => simp [unionOf, eventSum]
  | cons u rest ih =>
    have tail := ih fun w member => inside w (List.mem_cons_of_mem _ member)
    have union : stake price (S u ∪ unionOf S rest) ≤ stake price (S u) + stake price
        (unionOf S rest) := by
      unfold stake
      have := Finset.sum_union_inter (s₁ := S u) (s₂ := unionOf S rest) (f := price)
      omega
    have headPrice := stake_eq_sum_ite price (inside u List.mem_cons_self)
    have headInput := stake_eq_sum_ite (effectiveBalanceNat u) (inside u List.mem_cons_self)
    have split : ∑ v ∈ U, eventSum S (fun u v => (price v : ℤ) - effectiveBalanceNat u v)
          (u :: rest) v =
        (∑ v ∈ U, if v ∈ S u then (price v : ℤ) else 0) -
          (∑ v ∈ U, if v ∈ S u then (effectiveBalanceNat u v : ℤ) else 0) +
          ∑ v ∈ U, eventSum S (fun u v => (price v : ℤ) - effectiveBalanceNat u v) rest v := by
      simp only [eventSum, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      split <;> simp
    simp only [unionOf, List.map_cons, List.sum_cons, Nat.cast_add] at tail ⊢
    rw [split, ← headPrice, ← headInput]
    have cast := (Nat.cast_le (α := ℤ)).mpr union
    push_cast at cast
    linarith

/-- **A branch's credits less its removals are at most each key's credits, summed.**

Each update credits the keys of `C u`, at its input; the removals price each key of `removed`.

Each credited key is removed, and the branch credits each key at most once. -/
theorem credits_le (C : BeaconState preset fork → Finset ValidatorIndex)
    (price : ValidatorIndex → ℕ) (updates : List (BeaconState preset fork))
    (U removed : Finset ValidatorIndex) (inside : ∀ u ∈ updates, C u ⊆ U)
    (paid : ∀ u ∈ updates, C u ⊆ removed)
    (once : ∀ v ∈ U, (updates.map fun u => if v ∈ C u then 1 else 0).sum ≤ 1) :
    ((updates.map fun u => stake (effectiveBalanceNat u) (C u)).sum : ℤ) -
        (stake price removed : ℤ) ≤
      ∑ v ∈ U, eventSum C (fun u v => (effectiveBalanceNat u v : ℤ) - price v) updates v := by
  -- Split each key's events into its input prices and its count of credits.
  have events : ∀ v, eventSum C (fun u v => (effectiveBalanceNat u v : ℤ) - price v) updates v =
      eventSum C (fun u v => (effectiveBalanceNat u v : ℤ)) updates v -
        ((updates.map fun u => if v ∈ C u then 1 else 0).sum : ℕ) * (price v : ℤ) := by
    intro v
    clear inside paid once
    induction updates with
    | nil => simp [eventSum]
    | cons u rest ih =>
      simp only [eventSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      split <;> push_cast <;> ring
  have inputs : ((updates.map fun u => stake (effectiveBalanceNat u) (C u)).sum : ℤ) =
      ∑ v ∈ U, eventSum C (fun u v => (effectiveBalanceNat u v : ℤ)) updates v := by
    clear paid once events
    induction updates with
    | nil => simp [eventSum]
    | cons u rest ih =>
      have head := stake_eq_sum_ite (effectiveBalanceNat u) (inside u List.mem_cons_self)
      simp only [eventSum, List.map_cons, List.sum_cons, Nat.cast_add, Finset.sum_add_distrib]
        at ih ⊢
      rw [ih fun w member => inside w (List.mem_cons_of_mem _ member), head]
  -- A key counted once is removed, so the counts are paid by the removed set.
  have counts : ∑ v ∈ U, ((updates.map fun u => if v ∈ C u then 1 else 0).sum : ℕ) *
      (price v : ℤ) ≤ (stake price removed : ℤ) := by
    have each : ∀ v ∈ U, ((updates.map fun u => if v ∈ C u then 1 else 0).sum : ℕ) *
        (price v : ℤ) ≤ if v ∈ removed then (price v : ℤ) else 0 := by
      intro v member
      have le := once v member
      by_cases zero : (updates.map fun u => if v ∈ C u then 1 else 0).sum = 0
      · rw [zero]; split <;> simp
      · have one : (updates.map fun u => if v ∈ C u then 1 else 0).sum = 1 := by omega
        have credited : ∃ u ∈ updates, v ∈ C u := by
          by_contra none
          simp only [not_exists, not_and] at none
          apply zero
          rw [List.sum_eq_zero]
          intro x hx
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
          simp [none u hu]
        obtain ⟨u, hu, hv⟩ := credited
        rw [one]
        simp [paid u hu hv]
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.sum_filter]
    have sub : U.filter (· ∈ removed) ⊆ removed := fun v hv => (Finset.mem_filter.mp hv).2
    have := (Nat.cast_le (α := ℤ)).mpr (Finset.sum_le_sum_of_subset (f := price) sub)
    push_cast at this
    simpa [stake] using this
  simp only [events, Finset.sum_sub_distrib]
  rw [← inputs]
  linarith

/-! ## A key's readings along one branch run -/

/-- The coefficient of a key's move at an end whose input is in epoch `e`.

Each reading `(κ, t, r)` weighs the key's moves at the ends before epoch `t` by `κ`. -/
def readingCoeff (readings : List (ℤ × ℕ × ℕ)) (e : ℕ) : ℤ :=
  (readings.map fun r => if e < r.2.1 then r.1 else 0).sum

/-- **A key's weighted readings along a run are its weighted moves at the run's ends.**

Each reading `(κ, t, r)` reads the key at `r`, its split balance `s` moved by its ends before `t`.

Each is weighed against the key's price `s + u`.

Their sum is the run's ends weighed by `readingCoeff`, less the weights' sum times `u`. -/
theorem readings_eq {x y : ForkedBeaconState preset} {config : Config} {checks : SignatureChecks}
    (run : Run config checks x y) (i s u : ℕ) (readings : List (ℤ × ℕ × ℕ))
    (read : ∀ r ∈ readings, (r.2.2 : ℤ) - s = run.endAmount fun z w =>
      if (getCurrentEpoch z.state).toNat < r.2.1 then keyEndMove i z w else 0) :
    (readings.map fun r => r.1 * ((r.2.2 : ℤ) - (s + u))).sum =
      run.endAmount (fun z w => readingCoeff readings (getCurrentEpoch z.state).toNat *
        keyEndMove i z w) - (readings.map (·.1)).sum * u := by
  induction readings with
  | nil =>
    simp only [List.map_nil, List.sum_nil, readingCoeff, zero_mul]
    have zero : run.endAmount (fun _ _ => (0 : ℤ)) = 0 := by
      have := run.endAmount_const_mul 0 (fun _ _ => 0)
      simpa using this
    rw [zero]
    simp
  | cons r rest ih =>
    have tail := ih fun q member => read q (List.mem_cons_of_mem _ member)
    have head := read r List.mem_cons_self
    have scaled := run.endAmount_const_mul r.1 fun z w =>
      if (getCurrentEpoch z.state).toNat < r.2.1 then keyEndMove i z w else 0
    have split := run.endAmount_add
      (fun z w => r.1 * if (getCurrentEpoch z.state).toNat < r.2.1 then keyEndMove i z w else 0)
      (fun z w => readingCoeff rest (getCurrentEpoch z.state).toNat * keyEndMove i z w)
    have same : (fun z w => readingCoeff (r :: rest) (getCurrentEpoch z.state).toNat *
        keyEndMove i z w) = fun (z w : ForkedBeaconState preset) =>
        (r.1 * if (getCurrentEpoch z.state).toNat < r.2.1 then keyEndMove i z w else 0) +
          readingCoeff rest (getCurrentEpoch z.state).toNat * keyEndMove i z w := by
      funext z w
      simp only [readingCoeff, List.map_cons, List.sum_cons]
      split <;> ring
    simp only [List.map_cons, List.sum_cons]
    rw [same, split, scaled, ← head, tail]
    ring

/-- **One key's drift and events on one branch, as its weighted moves at the branch's ends.**

The key is read at the branch's last state, weighed `w`, at every end before epoch `L`.

Each update `x` of the branch reads it at `x`'s input, at the ends before epoch `after x`.

The update weighs it `ev x`: the bridge's admission and displacement weights are negative there.

Both are weighed against the key's price `s + u`. -/
theorem branch_eq {x y : ForkedBeaconState preset} {config : Config} {checks : SignatureChecks}
    (run : Run config checks x y) (i s u bLast L : ℕ) (w : ℤ)
    (lastRead : (bLast : ℤ) - s = run.endAmount fun z z' =>
      if (getCurrentEpoch z.state).toNat < L then keyEndMove i z z' else 0)
    (updates : List (BeaconState preset fork)) (after : BeaconState preset fork → ℕ)
    (ev : BeaconState preset fork → ℤ)
    (read : ∀ x ∈ updates, (balanceAt x i : ℤ) - s = run.endAmount fun z z' =>
      if (getCurrentEpoch z.state).toNat < after x then keyEndMove i z z' else 0) :
    w * ((bLast : ℤ) - (s + u)) +
        (updates.map fun x => ev x * ((balanceAt x i : ℤ) - (s + u))).sum =
      run.endAmount (fun z z' => ((if (getCurrentEpoch z.state).toNat < L then w else 0) +
        (updates.map fun x =>
          if (getCurrentEpoch z.state).toNat < after x then ev x else 0).sum) *
          keyEndMove i z z') - (w + (updates.map ev).sum) * u := by
  have eq := readings_eq run i s u ((w, L, bLast) :: updates.map fun x => (ev x, after x,
    balanceAt x i)) (by
      intro r member
      rcases List.mem_cons.mp member with rfl | member
      · exact lastRead
      · obtain ⟨x, mem, rfl⟩ := List.mem_map.mp member
        exact read x mem)
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at eq
  rw [eq]
  simp only [readingCoeff, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]

/-- **The ledger bridge is at most the sum over keys of their events on both branches.**

Branch A's admissions and credits weigh `2`, B's admissions `1`, displacements `2` and credits `3`.

Each credited key is removed, and each branch credits a key at most once. -/
theorem pinLedgerBridge_le (pq : .pq ≤ fork) (price : ValidatorIndex → ℕ)
    (updatesA updatesB : List (BeaconState preset fork))
    (removedA removedB U : Finset ValidatorIndex)
    (admA : ∀ x ∈ updatesA, updateWritten config pq x \ updateRead pq x ⊆ U)
    (admB : ∀ x ∈ updatesB, updateWritten config pq x \ updateRead pq x ⊆ U)
    (dispB : ∀ x ∈ updatesB, updateDisplaced config pq x ⊆ U)
    (credA : ∀ x ∈ updatesA, creditedAt pq x ⊆ U) (credB : ∀ x ∈ updatesB, creditedAt pq x ⊆ U)
    (paidA : ∀ x ∈ updatesA, creditedAt pq x ⊆ removedA)
    (paidB : ∀ x ∈ updatesB, creditedAt pq x ⊆ removedB)
    (onceA : ∀ v ∈ U, (updatesA.map fun x => if v ∈ creditedAt pq x then 1 else 0).sum ≤ 1)
    (onceB : ∀ v ∈ U, (updatesB.map fun x => if v ∈ creditedAt pq x then 1 else 0).sum ≤ 1) :
    pinLedgerBridge config pq price updatesA updatesB removedA removedB ≤
      ∑ v ∈ U, (eventSum (fun x => updateWritten config pq x \ updateRead pq x)
          (fun x v => (price v : ℤ) - effectiveBalanceNat x v) updatesB v +
        2 * eventSum (fun x => updateWritten config pq x \ updateRead pq x)
          (fun x v => (price v : ℤ) - effectiveBalanceNat x v) updatesA v +
        2 * eventSum (updateDisplaced config pq)
          (fun x v => (price v : ℤ) - effectiveBalanceNat x v) updatesB v +
        2 * eventSum (creditedAt pq) (fun x v => (effectiveBalanceNat x v : ℤ) - price v)
          updatesA v +
        3 * eventSum (creditedAt pq) (fun x v => (effectiveBalanceNat x v : ℤ) - price v)
          updatesB v) := by
  have sA := spend_le (fun x => updateWritten config pq x \ updateRead pq x) price updatesA U admA
  have sB := spend_le (fun x => updateWritten config pq x \ updateRead pq x) price updatesB U admB
  have dB := spend_le (updateDisplaced config pq) price updatesB U dispB
  have cA := credits_le (creditedAt pq) price updatesA U removedA credA paidA onceA
  have cB := credits_le (creditedAt pq) price updatesB U removedB credB paidB onceB
  have admSum : ∀ us : List (BeaconState preset fork), coreAdmittedSum config pq us =
      (us.map fun x => stake (effectiveBalanceNat x)
        (updateWritten config pq x \ updateRead pq x)).sum := fun _ => rfl
  have dispSum : ∀ us : List (BeaconState preset fork), coreDisplacedSum config pq us =
      (us.map fun x => stake (effectiveBalanceNat x) (updateDisplaced config pq x)).sum :=
    fun _ => rfl
  unfold pinLedgerBridge
  rw [coreAdmittedSet_eq_unionOf, coreAdmittedSet_eq_unionOf, coreDisplacedSet_eq_unionOf,
    admSum, admSum, dispSum, coreDepartedSum_eq, coreDepartedSum_eq]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

end EthLib.Consensus.Models.Network.PinJointKeys
