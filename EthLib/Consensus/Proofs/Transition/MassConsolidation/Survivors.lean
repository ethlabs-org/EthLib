module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Accounting
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Threshold

/-!
# Active validators after consolidation

`compute_validators` keeps activation epochs and cuts unregistered exits to at most the fork.

See fork.md:297–334 at 05eaf56ec.

The registration flag below means an eligible self-registration after the finality and key filters.

Activity does not require positive weight or a seat on a committee.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

/-- An active validator that holds a surviving key at the fork. -/
def ActiveSurvivor (fork activation exit : Nat) (registered : Bool) : Prop :=
  registered = true ∧ activation ≤ fork ∧ fork < exit

/-- The exit after transfers and key conversion, assuming sources do not hold a surviving key.

`apply_upgrade_consolidation` exits the source at the fork (fork.md:117–130 at 05eaf56ec). -/
def exitAfter (fork exit : Nat) (registered moved : Bool) : Nat :=
  if moved then fork else if registered then exit else min exit fork

/-- Exactly the active key holders survive, even when some targets have not activated. -/
theorem active_iff {registered moved : Bool} (disjoint : registered → moved = false)
    (fork activation exit : Nat) :
    (activation ≤ fork ∧ fork < exitAfter fork exit registered moved) ↔
      ActiveSurvivor fork activation exit registered := by
  cases registered <;> cases moved <;> simp [ActiveSurvivor, exitAfter] at * <;> omega

/-- A late write that misses the finality cutoff removes the key even at an active index. -/
theorem cutoff_iff (fork activation exit written cutoff : Nat) (eligible : Bool) :
    ActiveSurvivor fork activation exit (eligible && decide (written ≤ cutoff)) ↔
      ActiveSurvivor fork activation exit eligible ∧ written ≤ cutoff := by
  simp [ActiveSurvivor, and_assoc, and_left_comm, and_comm]

/-- A registered validator's weight is at most its cap. -/
theorem activeWeightBound {fork activation exit : Nat} {registered : Bool}
    (active : ActiveSurvivor fork activation exit registered) (target moved : Bool)
    (inc high base balance old stored : Nat) :
    (if registered then Threshold.weight target inc high base balance old
      else if moved then 0 else old) ≤ (if registered then Threshold.cap inc high base balance
      else stored) := by
  have h := Threshold.staleExcess registered target moved inc high base balance old stored
  simp only [active.1, Bool.true_or, ↓reduceIte] at h ⊢
  omega

variable {ι : Type} {xs : List ι} {fork : Nat} {activation exit : ι → Nat}
  {registered moved : ι → Bool}

/-- This tests only for active key holders at the upgrade epoch, not readiness.

Attesting candidates must also be unslashed, with activity checked at the fork and next epoch.

See `get_attesting_candidates` (pq/beacon-chain.md:1396–1404 at 05eaf56ec). -/
theorem candidates_iff (disjoint : ∀ i ∈ xs, registered i → moved i = false) :
    (∃ i ∈ xs, activation i ≤ fork ∧ fork < exitAfter fork (exit i) (registered i) (moved i)) ↔
      ∃ i ∈ xs, ActiveSurvivor fork (activation i) (exit i) (registered i) := by
  exact exists_congr fun i => and_congr_right fun hi => active_iff (disjoint i hi) _ _ _

/-- On the upgraded snapshot, test either epoch with its own activation and exit bounds. -/
theorem attestingCandidates_iff (disjoint : ∀ i ∈ xs, registered i → moved i = false)
    (slashed : ι → Bool) {epoch : Nat} (after : fork ≤ epoch) :
    (∃ i ∈ xs, activation i ≤ epoch ∧ epoch < exitAfter fork (exit i) (registered i) (moved i) ∧
      slashed i = false) ↔
      ∃ i ∈ xs, registered i ∧ activation i ≤ epoch ∧ epoch < exit i ∧ slashed i = false := by
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  have h := disjoint i hi
  cases r : registered i <;> cases m : moved i <;> simp [r, m, exitAfter] at h ⊢ <;> omega

/-- A registration alone cannot establish readiness when every eligible key is pending. -/
theorem noCandidates (disjoint : ∀ i ∈ xs, registered i → moved i = false)
    (pending : ∀ i ∈ xs, registered i → fork < activation i) (exit : ι → Nat) :
    ¬ ∃ i ∈ xs, activation i ≤ fork ∧ fork < exitAfter fork (exit i) (registered i) (moved i) := by
  rw [candidates_iff disjoint]
  rintro ⟨i, hi, key, act, _⟩
  exact Nat.not_lt_of_le act (pending i hi key)

variable {es : List (ι × ι)}

/-- An active target suffices, even if every other active validator moves. -/
theorem targetWitness (valid : ∀ e ∈ es, e.2 ∈ xs ∧ registered e.2)
    (disjoint : ∀ i ∈ xs, registered i → moved i = false)
    {e : ι × ι} (he : e ∈ es) (act : activation e.2 ≤ fork) (live : fork < exit e.2) :
    ∃ i ∈ xs, activation i ≤ fork ∧ fork < exitAfter fork (exit i) (registered i) (moved i) := by
  rw [candidates_iff disjoint]
  exact ⟨e.2, (valid e he).1, (valid e he).2, act, live⟩

/-- A unit of original stake counts exactly when its destination survives. -/
theorem activeBalance [DecidableEq ι] (unique : xs.Nodup) (b : ι → Nat)
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
    (disjoint : ∀ i ∈ xs, registered i → moved i = false)
    (activation exit : ι → Nat) (fork : Nat) :
    (xs.map fun i => if activation i ≤ fork ∧
        fork < exitAfter fork (exit i) (registered i) (moved i) then es.foldl move b i else 0).sum =
      (xs.map fun i => let j := destination es i
        if registered j ∧ activation j ≤ fork ∧ fork < exit j then b i else 0).sum := by
  let w := fun i => if registered i ∧ activation i ≤ fork ∧ fork < exit i then 1 else 0
  refine Eq.trans (b := (xs.map fun i => b i * w (destination es i)).sum) ?_ ?_
  · rw [← weighted xs unique b es valid w]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simp only [active_iff (disjoint i hi), ActiveSurvivor, w]
    split <;> simp
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    dsimp [w]
    split <;> simp

/-- Moving to pending targets leaves the same active balance as omitting the source registrations.

This compares actual balances at active indices only, keeping all eligible self-registrations fixed.

The two cases can differ in withdrawal address and timing. -/
theorem pendingBaseline [DecidableEq ι] (unique : xs.Nodup) (b : ι → Nat)
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
    (sources : (es.map Prod.fst).Nodup) (terminal : ∀ e ∈ es, e.2 ∉ es.map Prod.fst)
    (pending : ∀ e ∈ es, fork < activation e.2)
    (unregistered : ∀ e ∈ es, registered e.1 = false)
    (disjoint : ∀ i ∈ xs, registered i → moved i = false) (exit : ι → Nat) :
    (xs.map fun i => if activation i ≤ fork ∧
        fork < exitAfter fork (exit i) (registered i) (moved i) then es.foldl move b i else 0).sum =
      (xs.map fun i =>
        if registered i ∧ activation i ≤ fork ∧ fork < exit i then b i else 0).sum := by
  rw [activeBalance unique b valid disjoint]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : i ∈ es.map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    simp [oneHop sources terminal he, unregistered e he, Nat.not_le_of_lt (pending e he)]
  · simp [stationary h]

/-- The transfer pass cannot change the balance of a validator outside all selected pairs. -/
theorem unrelatedBalance [DecidableEq ι] {i : ι} (outside : ∀ e ∈ es, i ≠ e.1 ∧ i ≠ e.2)
    (b : ι → Nat) : es.foldl move b i = b i := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨s, t⟩ := outside e (by simp)
    rw [List.foldl_cons, ih (fun a ha => outside a (by simp [ha]))]
    simp [move, s, t]

private theorem member_le_sum {f : ι → Nat} {i : ι} (hi : i ∈ xs) : f i ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · exact Nat.le_add_left_of_le (ih h)

/-- The initial supply bound prevents overflow at every transfer, including the last. -/
theorem transferFits [DecidableEq ι] (unique : xs.Nodup) {b : ι → Nat}
    (supply : (xs.map b).sum < 2 ^ 64) {s t : ι}
    (valid : ∀ e ∈ es ++ [(s, t)], e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2) :
    es.foldl move b t + es.foldl move b s < 2 ^ 64 := by
  obtain ⟨_, ht, ne⟩ := valid (s, t) (by simp)
  rw [← conserved xs unique b _ valid] at supply
  have h := Nat.lt_of_le_of_lt (member_le_sum ht) supply
  simpa [List.foldl_append, move, Ne.symm ne] using h

/-- A source funds any whole-increment target weight up to both its balance and the base cap. -/
theorem fundedTarget [DecidableEq ι] (unique : xs.Nodup) (b : ι → Nat)
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
    (sources : (es.map Prod.fst).Nodup) (terminal : ∀ e ∈ es, e.2 ∉ es.map Prod.fst)
    {e : ι × ι} (he : e ∈ es) {inc high base amount : Nat} (pos : 0 < inc)
    (aligned : inc ∣ amount) (funds : amount ≤ b e.1) (floor : amount ≤ base)
    (le : base ≤ high) (old : Nat) :
    amount ≤ Threshold.weight true inc high base (es.foldl move b e.2) old := by
  obtain ⟨hs, ht, _⟩ := valid e he
  have funded : amount ≤ es.foldl move b e.2 := by
    rw [credit xs unique b es valid e.2 ht]
    apply Nat.le_trans _ (member_le_sum hs)
    simpa [oneHop sources terminal he] using funds
  have hd := Nat.div_le_div_right (c := inc) funded
  have rounded := Nat.mul_le_mul_left inc hd
  rw [Nat.mul_div_cancel' aligned] at rounded
  have eq := Nat.mod_add_div (es.foldl move b e.2) inc
  have lower := (Threshold.bounds pos le (es.foldl move b e.2)).1
  simp only [Threshold.weight, ↓reduceIte]
  omega

end EthLib.Consensus.MassConsolidation
