module

public import Std
import Mathlib.Data.List.Induction

/-!
# Accounting for whole-balance transfers at the PQ fork

We follow each initial balance to its destination.

`move` moves the entire source balance, as `apply_upgrade_consolidation` did at 05eaf56ec.

From b2ac52cef it moves an amount, which `transfer` below models.

If no target is a source, each balance moves at most once.

The model uses natural numbers.

`MassConsolidation.balanceOf_applyUpgradeConsolidation` proves that a transfer is `transfer`.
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

/-! ## Transfers of an amount (b2ac52cef)

From b2ac52cef `apply_upgrade_consolidation` moves an amount, not the whole source balance.

The target gains the amount, then the source loses it, stopping at zero, as `decrease_balance`.

The amount stays on the event, so a fold reads it and never reconstructs it from final balances. -/

/-- Move the amount `e.2.2` from `e.1` to `e.2.1`: the target gains it, then the source loses it.

The source's balance stops at zero, as `decrease_balance` does. -/
def transfer (b : ι → Nat) (e : ι × ι × Nat) (i : ι) : Nat :=
  if i = e.1 then (if i = e.2.1 then b i + e.2.2 else b i) - e.2.2
  else if i = e.2.1 then b i + e.2.2 else b i

/-- The amounts that the events send into `x`. -/
def inflowOf (es : List (ι × ι × Nat)) (x : ι) : Nat :=
  ((es.filter fun e => decide (e.2.1 = x)).map (·.2.2)).sum

/-- The amounts that the events send out of `x`. -/
def outflowOf (es : List (ι × ι × Nat)) (x : ι) : Nat :=
  ((es.filter fun e => decide (e.1 = x)).map (·.2.2)).sum

/-- A sum over a list is the same over any permutation of it. -/
private theorem sum_perm_any {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

/-- A sum with one term replaced, plus the old term, is the old sum plus the new term. -/
private theorem sum_replace (b : ι → Nat) (s : ι) (c : Nat) :
    ∀ {xs : List ι}, xs.Nodup → s ∈ xs →
      (xs.map fun x => if x = s then c else b x).sum + b s = (xs.map b).sum + c
  | [], _, absent => absurd absent List.not_mem_nil
  | x :: xs, unique, member => by
    simp only [List.nodup_cons] at unique
    simp only [List.map_cons, List.sum_cons]
    by_cases same : x = s
    · subst same
      have rest : (xs.map fun y => if y = x then c else b y) = xs.map b :=
        List.map_congr_left fun y hy => by
          have : y ≠ x := fun h => unique.1 (h ▸ hy)
          simp [this]
      simp only [↓reduceIte, rest]
      omega
    · have inner := sum_replace b s c unique.2 ((List.mem_cons.mp member).resolve_left
        (Ne.symm same))
      simp only [same, ↓reduceIte]
      omega

/-- One transfer of at most the source's balance, between two indices of `xs`, keeps the sum. -/
theorem transfer_sum (xs : List ι) (unique : xs.Nodup) (b : ι → Nat) {e : ι × ι × Nat}
    (hs : e.1 ∈ xs) (ht : e.2.1 ∈ xs) (apart : e.1 ≠ e.2.1) (fits : e.2.2 ≤ b e.1) :
    (xs.map (transfer b e)).sum = (xs.map b).sum := by
  let g := fun x => if x = e.2.1 then b e.2.1 + e.2.2 else b x
  have one := sum_replace b e.2.1 (b e.2.1 + e.2.2) unique ht
  have two := sum_replace g e.1 (b e.1 - e.2.2) unique hs
  have gs : g e.1 = b e.1 := by simp [g, apart]
  have same : (xs.map (transfer b e)) = xs.map fun x => if x = e.1 then b e.1 - e.2.2 else g x :=
    List.map_congr_left fun x _ => by
      by_cases hx : x = e.1
      · subst hx; simp [transfer, apart]
      · by_cases hy : x = e.2.1
        · subst hy; simp [transfer, hx, g]
        · simp [transfer, hx, hy, g]
  have gsum : (xs.map g).sum = (xs.map fun x => if x = e.2.1 then b e.2.1 + e.2.2 else b x).sum :=
    rfl
  rw [same]
  rw [gs] at two
  omega

/-- **The balance after a fold of transfers.**

The sources are distinct, and no target is a source.

Then each index holds its balance plus what it received, less what it sent, stopping at zero.

A source receives nothing, and any other index sends nothing. -/
theorem foldl_transfer_apply (b : ι → Nat) :
    ∀ {es : List (ι × ι × Nat)}, (es.map Prod.fst).Nodup →
      (∀ e ∈ es, e.2.1 ∉ es.map Prod.fst) → ∀ x,
        es.foldl transfer b x = b x + inflowOf es x - outflowOf es x := by
  intro es
  induction es using List.reverseRecOn with
  | nil => intro _ _ x; simp [inflowOf, outflowOf]
  | append_singleton es e ih =>
    intro sources terminal x
    have sources' : (es.map Prod.fst).Nodup := by
      simp only [List.map_append, List.map_cons, List.map_nil] at sources
      exact (List.nodup_append.mp sources).1
    have fresh : e.1 ∉ es.map Prod.fst := by
      simp only [List.map_append, List.map_cons, List.map_nil] at sources
      exact fun named =>
        (List.nodup_append.mp sources).2.2 _ named _ (List.mem_singleton_self _) rfl
    have terminal' : ∀ f ∈ es, f.2.1 ∉ es.map Prod.fst := fun f member named =>
      terminal f (List.mem_append_left _ member)
        (by simp only [List.map_append]; exact List.mem_append_left _ named)
    have eIn : e ∈ es ++ [e] := List.mem_append_right _ (List.mem_singleton_self _)
    -- The target of `e` is no source, and the source of `e` is no target.
    have targetNotSource : e.2.1 ∉ (es ++ [e]).map Prod.fst := terminal e eIn
    have sourceNoInflow : inflowOf es e.1 = 0 := by
      unfold inflowOf
      rw [List.filter_eq_nil_iff.mpr fun f member => by
        simp only [decide_eq_true_eq]
        intro same
        exact terminal f (List.mem_append_left _ member)
          (by rw [same]; exact List.mem_map_of_mem eIn)]
      rfl
    have targetNoOutflow : ∀ y, y ∉ es.map Prod.fst → outflowOf es y = 0 := by
      intro y absent
      unfold outflowOf
      rw [List.filter_eq_nil_iff.mpr fun f member => by
        simp only [decide_eq_true_eq]
        intro same
        exact absent (same ▸ List.mem_map_of_mem member)]
      rfl
    have apart : e.1 ≠ e.2.1 := fun same =>
      targetNotSource (same ▸ List.mem_map_of_mem eIn)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [transfer, inflowOf, outflowOf, List.filter_append, List.map_append, List.sum_append,
      List.filter_cons, List.filter_nil]
    have prior := ih sources' terminal'
    unfold inflowOf outflowOf at prior
    unfold inflowOf at sourceNoInflow
    unfold outflowOf at targetNoOutflow
    by_cases isSource : x = e.1
    · rw [isSource]
      have h0 := targetNoOutflow e.1 fresh
      simp [apart, Ne.symm apart, prior, sourceNoInflow, h0]
    · by_cases isTarget : x = e.2.1
      · rw [isTarget]
        have notSource : e.2.1 ∉ es.map Prod.fst := fun named =>
          targetNotSource (by simp only [List.map_append, List.mem_append]; exact .inl named)
        have h0 := targetNoOutflow e.2.1 notSource
        simp [Ne.symm apart, apart, prior, h0]
        omega
      · have n1 : ¬ e.2.1 = x := fun h => isTarget h.symm
        have n2 : ¬ e.1 = x := fun h => isSource h.symm
        simp [isSource, isTarget, n1, n2, prior]

/-- **Transfers conserve the sum** over a list that holds every endpoint.

The sources are distinct, no target is a source, and each amount is at most its source's balance.
-/
theorem transfer_conserved (xs : List ι) (unique : xs.Nodup) (b : ι → Nat)
    {es : List (ι × ι × Nat)} (sources : (es.map Prod.fst).Nodup)
    (terminal : ∀ e ∈ es, e.2.1 ∉ es.map Prod.fst)
    (inside : ∀ e ∈ es, e.1 ∈ xs ∧ e.2.1 ∈ xs) (fits : ∀ e ∈ es, e.2.2 ≤ b e.1) :
    (xs.map (es.foldl transfer b)).sum = (xs.map b).sum := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih =>
    have sources' : (es.map Prod.fst).Nodup := by
      simp only [List.map_append, List.map_cons, List.map_nil] at sources
      exact (List.nodup_append.mp sources).1
    have fresh : e.1 ∉ es.map Prod.fst := by
      simp only [List.map_append, List.map_cons, List.map_nil] at sources
      exact fun named =>
        (List.nodup_append.mp sources).2.2 _ named _ (List.mem_singleton_self _) rfl
    have terminal' : ∀ f ∈ es, f.2.1 ∉ es.map Prod.fst := fun f member named =>
      terminal f (List.mem_append_left _ member)
        (by simp only [List.map_append]; exact List.mem_append_left _ named)
    have eIn : e ∈ es ++ [e] := List.mem_append_right _ (List.mem_singleton_self _)
    have apart : e.1 ≠ e.2.1 := fun same => terminal e eIn (same ▸ List.mem_map_of_mem eIn)
    -- Before its event, the source still holds its starting balance.
    have before : es.foldl transfer b e.1 = b e.1 := by
      rw [foldl_transfer_apply b sources' terminal']
      have noIn : inflowOf es e.1 = 0 := by
        unfold inflowOf
        rw [List.filter_eq_nil_iff.mpr fun f member => by
          simp only [decide_eq_true_eq]
          intro same
          exact terminal f (List.mem_append_left _ member)
            (by rw [same]; exact List.mem_map_of_mem eIn)]
        rfl
      have noOut : outflowOf es e.1 = 0 := by
        unfold outflowOf
        rw [List.filter_eq_nil_iff.mpr fun f member => by
          simp only [decide_eq_true_eq]
          intro same
          exact fresh (same ▸ List.mem_map_of_mem member)]
        rfl
      rw [noIn, noOut]; rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [transfer_sum xs unique _ (inside e eIn).1 (inside e eIn).2 apart
      (by rw [before]; exact fits e eIn)]
    exact ih sources' terminal' (fun f member => inside f (List.mem_append_left _ member))
      (fun f member => fits f (List.mem_append_left _ member))

/-- A fold of transfers keeps the balance of an index that is no event's source or target. -/
theorem foldl_transfer_unrelated {i : ι} :
    ∀ {es : List (ι × ι × Nat)}, (∀ e ∈ es, i ≠ e.1 ∧ i ≠ e.2.1) →
      ∀ b : ι → Nat, es.foldl transfer b i = b i
  | [], _, _ => rfl
  | e :: es, outside, b => by
    obtain ⟨s, t⟩ := outside e List.mem_cons_self
    rw [List.foldl_cons,
      foldl_transfer_unrelated (fun f member => outside f (List.mem_cons_of_mem _ member))]
    simp [transfer, s, t]

/-- **Reordering transfers keeps every balance**, with distinct sources and no target a source.

The amounts stay on the events, so a target's inflow is the same sum in either order. -/
theorem transfer_perm (b : ι → Nat) {es fs : List (ι × ι × Nat)} (perm : es.Perm fs)
    (sources : (es.map Prod.fst).Nodup) (terminal : ∀ e ∈ es, e.2.1 ∉ es.map Prod.fst) :
    es.foldl transfer b = fs.foldl transfer b := by
  have p := perm.map Prod.fst
  have tf : ∀ e ∈ fs, e.2.1 ∉ fs.map Prod.fst := fun e he hm =>
    terminal e (perm.mem_iff.mpr he) (p.mem_iff.mpr hm)
  funext x
  rw [foldl_transfer_apply b sources terminal, foldl_transfer_apply b (p.nodup_iff.mp sources) tf]
  have inflow : inflowOf es x = inflowOf fs x := sum_perm_any (perm.filter _) _
  have outflow : outflowOf es x = outflowOf fs x := sum_perm_any (perm.filter _) _
  rw [inflow, outflow]

end EthLib.Consensus.MassConsolidation
