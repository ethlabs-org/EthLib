module

public import Std

/-!
# Accounting for whole-balance transfers at the PQ fork

We follow each initial balance to its destination.

`apply_upgrade_consolidation` moves the entire source balance (fork.md:117–130 at 05eaf56ec).

If no target is a source, each balance moves at most once.

The model uses natural numbers.

`MassConsolidation.balanceOf_applyUpgradeConsolidation` proves that a successful transfer is `move`.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

variable {ι : Type} [DecidableEq ι]

/-- Move the entire source balance to a distinct target. -/
def move (b : ι → Nat) (e : ι × ι) (i : ι) : Nat :=
  if i = e.1 then 0 else if i = e.2 then b i + b e.1 else b i

/-- The final location of the balance that starts at `i`. -/
def destination (es : List (ι × ι)) (i : ι) : ι :=
  es.foldl (fun j e => if j = e.1 then e.2 else j) i

omit [DecidableEq ι] in
private theorem sum_perm {xs ys : List ι} (h : xs.Perm ys) (f : ι → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem move_sum (xs : List ι) (unique : xs.Nodup) (b : ι → Nat) (s t : ι)
    (hs : s ∈ xs) (ht : t ∈ xs) (hne : s ≠ t) (w : ι → Nat) :
    (xs.map fun i => move b (s, t) i * w i).sum =
      (xs.map fun i => b i * w (if i = s then t else i)).sum := by
  -- Put the two affected positions first, leaving a common tail.
  have p := List.perm_cons_erase hs
  have ht' : t ∈ xs.erase s := (List.mem_cons.mp (p.mem_iff.mp ht)).resolve_left hne.symm
  have q := p.trans ((List.perm_cons_erase ht').cons s)
  have nd := q.nodup_iff.mp unique
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  rw [sum_perm q, sum_perm q]
  generalize (xs.erase s).erase t = rest at *
  have same : (rest.map fun i => move b (s, t) i * w i) =
      rest.map fun i => b i * w (if i = s then t else i) := by
    apply List.map_congr_left
    intro i hi
    have a : i ≠ s := fun h => nd.1.2 (h ▸ hi)
    have c : i ≠ t := fun h => nd.2.1 (h ▸ hi)
    simp [move, a, c]
  simp only [List.map_cons, List.sum_cons, same]
  simp [move, hne.symm, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Weighting the final balances is equivalent to weighting each initial balance at its destination.

This also covers chains and repeated sources. -/
theorem weighted (xs : List ι) (unique : xs.Nodup) (b : ι → Nat) (es : List (ι × ι))
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2) (w : ι → Nat) :
    (xs.map fun i => es.foldl move b i * w i).sum =
      (xs.map fun i => b i * w (destination es i)).sum := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hs, ht, hne⟩ := valid e (by simp)
    rw [List.foldl_cons, ih _ (fun a ha => valid a (by simp [ha]))]
    exact move_sum xs unique b e.1 e.2 hs ht hne (fun i => w (destination es i))

/-- Transfers conserve actual balances, regardless of their order. -/
theorem conserved (xs : List ι) (unique : xs.Nodup) (b : ι → Nat) (es : List (ι × ι))
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2) :
    (xs.map (es.foldl move b)).sum = (xs.map b).sum := by
  simpa using weighted xs unique b es valid (fun _ => 1)

/-- The exact final balance, including the target's own stake. -/
theorem credit (xs : List ι) (unique : xs.Nodup) (b : ι → Nat) (es : List (ι × ι))
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2) (j : ι) (hj : j ∈ xs) :
    es.foldl move b j = (xs.map fun i => if destination es i = j then b i else 0).sum := by
  have h := weighted xs unique b es valid (fun i => if i = j then 1 else 0)
  rw [sum_perm (List.perm_cons_erase hj)] at h
  have absent := (List.nodup_cons.mp ((List.perm_cons_erase hj).nodup_iff.mp unique)).1
  have zero : ∀ l : List ι, j ∉ l →
      (l.map fun i => es.foldl move b i * (if i = j then 1 else 0)).sum = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.mem_cons, not_or]
      intro ha
      simp [Ne.symm ha.1, ih ha.2]
  simp only [List.map_cons, List.sum_cons, zero _ absent] at h
  have mul (n : Nat) (p : Prop) [Decidable p] : n * (if p then 1 else 0) = if p then n else 0 := by
    split <;> simp
  simpa [mul] using h

/-- A balance outside the source set stays put. -/
theorem stationary {es : List (ι × ι)} {i : ι} (h : i ∉ es.map Prod.fst) :
    destination es i = i := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simpa [destination, h.1] using ih h.2

/-- A selected source's balance reaches its named target in one hop.

`get_consolidation_targets` requires a self-registration (fork.md:88–109, 244–257 at 05eaf56ec).

Heze allows at most one registration per validator (heze/beacon-chain.md:86–88).

Thus a selected target cannot also register as a source, which gives `terminal`. -/
theorem oneHop {es : List (ι × ι)} (sources : (es.map Prod.fst).Nodup)
    (terminal : ∀ e ∈ es, e.2 ∉ es.map Prod.fst) {e : ι × ι} (he : e ∈ es) :
    destination es e.1 = e.2 := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    simp only [List.map_cons, List.nodup_cons] at sources
    have tail : ∀ x ∈ es, x.2 ∉ es.map Prod.fst := by
      intro x hx hm
      exact terminal x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hm)
    rcases List.mem_cons.mp he with rfl | h
    · have ht := terminal e (by simp)
      simp only [List.map_cons, List.mem_cons, not_or] at ht
      simpa [destination] using stationary ht.2
    · have ne : e.1 ≠ a.1 := fun eq => sources.1 (eq ▸ List.mem_map_of_mem h)
      simpa [destination, ne] using ih sources.2 tail h

/-- Reordering selected transfers preserves each balance, even when targets repeat. -/
theorem orderIndependent (xs : List ι) (unique : xs.Nodup) (b : ι → Nat)
    {es fs : List (ι × ι)} (perm : es.Perm fs)
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
    (sources : (es.map Prod.fst).Nodup) (terminal : ∀ e ∈ es, e.2 ∉ es.map Prod.fst)
    (j : ι) (hj : j ∈ xs) : es.foldl move b j = fs.foldl move b j := by
  have p := perm.map Prod.fst
  have tf : ∀ e ∈ fs, e.2 ∉ fs.map Prod.fst := fun e he hm =>
    terminal e (perm.mem_iff.mpr he) (p.mem_iff.mpr hm)
  rw [credit xs unique b es valid j hj,
      credit xs unique b fs (fun e he => valid e (perm.mem_iff.mpr he)) j hj]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : i ∈ es.map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    rw [oneHop sources terminal he, oneHop (p.nodup_iff.mp sources) tf (perm.mem_iff.mp he)]
  · rw [stationary h, stationary (fun hm => h (p.mem_iff.mpr hm))]

end EthLib.Consensus.MassConsolidation
