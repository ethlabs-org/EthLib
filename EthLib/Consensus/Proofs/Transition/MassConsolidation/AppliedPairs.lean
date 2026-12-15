module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Bridge
import Mathlib.Data.List.Induction

/-!
# Which consolidations the PQ upgrade applies, and in which order

The merge loop of `process_validator_pq_registrations` is at 60f972c2b, fork.md :184–192.

It reads the pairs of `get_consolidation_targets` in registration order.

A pair applies when its target is compounding after the credential switch.

Its source and its target must be active at the upgrade epoch (fe6624861).

The two balances must also be at most `MAX_EFFECTIVE_BALANCE_PQ + EFFECTIVE_BALANCE_INCREMENT`.

`cappedSelect` is that loop on natural balances, with the limit as a parameter.

`appliedConsolidations_eq_cappedSelect` shows that the library's pass applies exactly its pairs.

That pass is the port of task 382's second part; these facts claim nothing beyond it.

`cappedSelect_filter` shows that a target's pairs depend only on that target's own sources.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

open Base

variable {preset : Preset}

/-! ## A fold of `move` with distinct sources and terminal targets -/

/-- The sum of the starting balances of the sources of `acc` whose pairs end at `x`. -/
def inflow (b : ValidatorIndex → Nat) (acc : List (ValidatorIndex × ValidatorIndex))
    (x : ValidatorIndex) : Nat :=
  ((acc.filter fun q => decide (q.2 = x)).map fun q => b q.1).sum

/-- A fold of `move` with distinct sources and no target among them.

After it a source holds nothing.

Any other index holds its balance plus the balances of the sources that end there. -/
theorem foldl_move_apply {b : ValidatorIndex → Nat} :
    ∀ {acc : List (ValidatorIndex × ValidatorIndex)}, (acc.map Prod.fst).Nodup →
      (∀ q ∈ acc, q.2 ∉ acc.map Prod.fst) → ∀ x,
        acc.foldl move b x = if x ∈ acc.map Prod.fst then 0 else b x + inflow b acc x := by
  intro acc
  induction acc using List.reverseRecOn with
  | nil => intro _ _ x; simp [inflow]
  | append_singleton acc q ih =>
    intro sources terminal x
    have sources' : (acc.map Prod.fst).Nodup := by
      simp only [List.map_append, List.map_cons, List.map_nil] at sources
      exact sources.sublist (List.sublist_append_left _ _)
    have terminal' : ∀ r ∈ acc, r.2 ∉ acc.map Prod.fst := fun r member named =>
      terminal r (List.mem_append_left _ member)
        (by simp only [List.map_append]; exact List.mem_append_left _ named)
    have fresh : q.1 ∉ acc.map Prod.fst := by
      simp only [List.map_append, List.map_cons, List.map_nil] at sources
      exact fun named =>
        (List.nodup_append.mp sources).2.2 _ named _ (List.mem_singleton_self _) rfl
    have qTerminal : q.2 ∉ (acc ++ [q]).map Prod.fst := terminal q (by simp)
    have notTarget : ∀ r ∈ acc, r.2 ≠ q.1 := fun r member same =>
      terminal r (List.mem_append_left _ member) (by simp [same])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, move]
    rw [ih sources' terminal' x, ih sources' terminal' q.1]
    simp only [fresh, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton]
    have noInflow : inflow b acc q.1 = 0 := by
      unfold inflow
      rw [List.filter_eq_nil_iff.mpr (fun r member => by simpa using notTarget r member)]
      rfl
    by_cases hx : x = q.1
    · subst hx; simp
    · have split : inflow b (acc ++ [q]) x =
          inflow b acc x + if q.2 = x then b q.1 else 0 := by
        unfold inflow
        rw [List.filter_append]
        split <;> simp_all
      by_cases ht : x = q.2
      · subst ht
        have notSource : q.2 ∉ acc.map Prod.fst := fun named =>
          qTerminal (by simp only [List.map_append]; exact List.mem_append_left _ named)
        simp [hx, notSource, split, noInflow, Nat.add_assoc]
      · by_cases src : x ∈ acc.map Prod.fst
        · simp [hx, ht, src]
        · simp [hx, ht, src, split, Ne.symm ht]

/-! ## The merge loop on natural balances -/

/-- The merge loop on balances `b`, from the applied pairs `acc`, over the pairs `l` in order.

A pair applies when `eligible` holds for it, and the balances add up to `limit` or less.

They are the source's, the target's, and those of the sources applied into the target so far. -/
def cappedSelect (b : ValidatorIndex → Nat) (eligible : ValidatorIndex × ValidatorIndex → Bool)
    (limit : Nat) :
    List (ValidatorIndex × ValidatorIndex) → List (ValidatorIndex × ValidatorIndex) →
      List (ValidatorIndex × ValidatorIndex)
  | acc, [] => acc
  | acc, p :: l =>
    if eligible p = true ∧ b p.1 + b p.2 + inflow b acc p.2 ≤ limit then
      cappedSelect b eligible limit (acc ++ [p]) l
    else cappedSelect b eligible limit acc l

/-- The loop keeps the pairs applied so far, and appends some of `l`, in order. -/
theorem cappedSelect_eq_append (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (limit : Nat) :
    ∀ (acc l : List (ValidatorIndex × ValidatorIndex)),
      ∃ new, new.Sublist l ∧ cappedSelect b eligible limit acc l = acc ++ new
  | acc, [] => ⟨[], .slnil, by simp [cappedSelect]⟩
  | acc, p :: l => by
    unfold cappedSelect
    split
    · obtain ⟨new, sub, eq⟩ := cappedSelect_eq_append b eligible limit (acc ++ [p]) l
      exact ⟨p :: new, sub.cons_cons p, by simp [eq]⟩
    · obtain ⟨new, sub, eq⟩ := cappedSelect_eq_append b eligible limit acc l
      exact ⟨new, sub.cons p, eq⟩

/-- Running the loop over two lists in turn is running it over their concatenation. -/
theorem cappedSelect_append (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (limit : Nat) :
    ∀ (acc first second : List (ValidatorIndex × ValidatorIndex)),
      cappedSelect b eligible limit acc (first ++ second) =
        cappedSelect b eligible limit (cappedSelect b eligible limit acc first) second
  | acc, [], second => rfl
  | acc, p :: first, second => by
    simp only [List.cons_append, cappedSelect]
    split <;> exact cappedSelect_append b eligible limit _ first second

/-- Only the pairs into `x` count towards the inflow at `x`. -/
private theorem inflow_filter (b : ValidatorIndex → Nat)
    (acc : List (ValidatorIndex × ValidatorIndex)) (x : ValidatorIndex) :
    inflow b (acc.filter fun q => decide (q.2 = x)) x = inflow b acc x := by
  unfold inflow
  rw [List.filter_filter]
  simp

/-- **A target's pairs depend only on its own sources, in their order.**

The pairs that the loop applies into `t` are those it applies on the pairs into `t` alone. -/
theorem cappedSelect_filter (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (limit : Nat) (t : ValidatorIndex) :
    ∀ (acc l : List (ValidatorIndex × ValidatorIndex)),
      (cappedSelect b eligible limit acc l).filter (fun q => decide (q.2 = t)) =
        cappedSelect b eligible limit (acc.filter fun q => decide (q.2 = t))
          (l.filter fun q => decide (q.2 = t))
  | acc, [] => by simp [cappedSelect]
  | acc, p :: l => by
    by_cases into : p.2 = t
    · subst into
      simp only [cappedSelect, List.filter_cons, decide_true, ↓reduceIte, inflow_filter]
      split
      · rw [cappedSelect_filter b eligible limit p.2 (acc ++ [p]) l]
        simp
      · exact cappedSelect_filter b eligible limit p.2 acc l
    · simp only [cappedSelect, List.filter_cons, into, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      split
      · rw [cappedSelect_filter b eligible limit t (acc ++ [p]) l]
        simp [into]
      · exact cappedSelect_filter b eligible limit t acc l

/-- **Order corollary.** Two lists that keep each target's sources in order apply the same pairs.

The applied pairs are a permutation of each other. -/
theorem cappedSelect_perm_of_filter (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (limit : Nat)
    {l₁ l₂ : List (ValidatorIndex × ValidatorIndex)}
    (same : ∀ t, l₁.filter (fun q => decide (q.2 = t)) = l₂.filter fun q => decide (q.2 = t)) :
    (cappedSelect b eligible limit [] l₁).Perm (cappedSelect b eligible limit [] l₂) := by
  rw [List.perm_iff_count]
  intro p
  have one := cappedSelect_filter b eligible limit p.2 [] l₁
  have two := cappedSelect_filter b eligible limit p.2 [] l₂
  rw [same p.2] at one
  rw [← List.count_filter (p := fun q => decide (q.2 = p.2)) (by simp), one, ← two,
    List.count_filter (by simp)]

/-- A sum over a list is the same over any permutation of it. -/
private theorem sum_perm {xs ys : List (ValidatorIndex × ValidatorIndex)} (h : xs.Perm ys)
    (f : ValidatorIndex × ValidatorIndex → Nat) : (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Two permuted folds of `move`, with distinct sources and no target among them, agree. -/
theorem foldl_move_perm {b : ValidatorIndex → Nat} {a₁ a₂ : List (ValidatorIndex × ValidatorIndex)}
    (perm : a₁.Perm a₂) (sources : (a₁.map Prod.fst).Nodup)
    (terminal : ∀ q ∈ a₁, q.2 ∉ a₁.map Prod.fst) : a₁.foldl move b = a₂.foldl move b := by
  have sources₂ : (a₂.map Prod.fst).Nodup := (perm.map _).nodup_iff.mp sources
  have terminal₂ : ∀ q ∈ a₂, q.2 ∉ a₂.map Prod.fst := fun q member named =>
    terminal q (perm.mem_iff.mpr member) ((perm.map _).mem_iff.mpr named)
  funext x
  rw [foldl_move_apply sources terminal, foldl_move_apply sources₂ terminal₂]
  have mem : x ∈ a₁.map Prod.fst ↔ x ∈ a₂.map Prod.fst := (perm.map _).mem_iff
  have flow : inflow b a₁ x = inflow b a₂ x := sum_perm (perm.filter _) _
  simp only [mem, flow]

/-- **Applied iff.** With distinct sources, a pair applies exactly when two things hold.

It is eligible.

Its balances, with the sources applied into its target before it, are at most `limit`. -/
theorem mem_cappedSelect_iff (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (limit : Nat)
    {before after : List (ValidatorIndex × ValidatorIndex)}
    {p : ValidatorIndex × ValidatorIndex}
    (sources : ((before ++ p :: after).map Prod.fst).Nodup) :
    p ∈ cappedSelect b eligible limit [] (before ++ p :: after) ↔
      eligible p = true ∧
        b p.1 + b p.2 + inflow b (cappedSelect b eligible limit [] before) p.2 ≤ limit := by
  rw [cappedSelect_append]
  obtain ⟨earlier, earlierSub, earlierEq⟩ := cappedSelect_eq_append b eligible limit [] before
  simp only [List.nil_append] at earlierEq
  simp only [List.map_append, List.map_cons] at sources
  have notBefore : p ∉ earlier := fun member =>
    (List.nodup_append.mp sources).2.2 _ (List.mem_map_of_mem (earlierSub.subset member)) _
      List.mem_cons_self rfl
  have notAfter : ∀ q ∈ after, q ≠ p := fun q member same => by
    subst same
    exact (List.nodup_cons.mp (List.nodup_append.mp sources).2.1).1 (List.mem_map_of_mem member)
  rw [earlierEq]
  unfold cappedSelect
  split
  · rename_i holds
    obtain ⟨new, newSub, newEq⟩ := cappedSelect_eq_append b eligible limit (earlier ++ [p]) after
    simp only [newEq, List.mem_append, List.mem_singleton, true_or, or_true, true_iff]
    exact holds
  · rename_i fails
    obtain ⟨new, newSub, newEq⟩ := cappedSelect_eq_append b eligible limit earlier after
    simp only [newEq, List.mem_append, notBefore, false_or]
    exact ⟨fun member => absurd rfl (notAfter p (newSub.subset member)), fun holds =>
      absurd holds fails⟩

/-! ## The merge loop of the upgrade is `cappedSelect` -/

/-- The limit of the merge loop, `MAX_EFFECTIVE_BALANCE_PQ + EFFECTIVE_BALANCE_INCREMENT`. -/
def mergeLimit (preset : Preset) : Nat :=
  preset.MAX_EFFECTIVE_BALANCE_PQ.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- A balance that `getBalance` reads is `balanceOf`. -/
private theorem balanceOf_of_getBalance {s : BeaconState preset .hegota} {i : ValidatorIndex}
    {x : Gwei} (read : getBalance s i = .ok x) : balanceOf s i = x.toNat := by
  rw [getBalance_eq_getBalanceAt, getBalanceAt_eq_ok_iff] at read
  simp [balanceOf, read]

/-- Whether validator `i` of `s` is active at the current epoch of `s`, `false` past the registry.
-/
def activeAt (s : BeaconState preset .hegota) (i : ValidatorIndex) : Bool :=
  (s.validators.data[i.toNat]?).any fun v => isActiveValidator v (getCurrentEpoch s)

/-- One successful pass of the merge loop, on natural balances and activity. -/
private theorem applyCappedConsolidation_step {thresholds : Std.TreeMap Nat Gwei}
    {s s' : BeaconState preset .hegota} {acc acc' : List (ValidatorIndex × ValidatorIndex)}
    {p : ValidatorIndex × ValidatorIndex}
    (ok : applyCappedConsolidation thresholds (s, acc) p = .ok (s', acc')) :
    if thresholds.contains p.2.toNat = true ∧ activeAt s p.1 = true ∧ activeAt s p.2 = true ∧
        balanceOf s p.1 + balanceOf s p.2 ≤ mergeLimit preset then
      applyUpgradeConsolidation s p.1 p.2 = .ok s' ∧ acc' = acc ++ [p]
    else s' = s ∧ acc' = acc := by
  unfold applyCappedConsolidation at ok
  dsimp only at ok
  by_cases contains : thresholds.contains p.2.toNat = true
  case neg =>
    have no : thresholds.contains p.2.toNat = false := Bool.eq_false_iff.mpr contains
    simp only [no, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at ok
    simp [no, ok.1, ok.2]
  simp only [contains, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at ok
  obtain ⟨u, uOk, ok⟩ := ok
  have uRead : activeAt s p.1 = isActiveValidator u (getCurrentEpoch s) := by
    simp [activeAt, getValidator_eq_ok_iff.mp uOk]
  by_cases uOn : isActiveValidator u (getCurrentEpoch s) = true
  case neg =>
    have no : isActiveValidator u (getCurrentEpoch s) = false := Bool.eq_false_iff.mpr uOn
    simp only [no, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp [uRead, no]
  simp only [uOn, ↓reduceIte, bind_ok_iff] at ok
  obtain ⟨w, wOk, ok⟩ := ok
  have wRead : activeAt s p.2 = isActiveValidator w (getCurrentEpoch s) := by
    simp [activeAt, getValidator_eq_ok_iff.mp wOk]
  by_cases wOn : isActiveValidator w (getCurrentEpoch s) = true
  case neg =>
    have no : isActiveValidator w (getCurrentEpoch s) = false := Bool.eq_false_iff.mpr wOn
    simp only [no, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp [wRead, no]
  simp only [wOn, ↓reduceIte, bind_ok_iff] at ok
  obtain ⟨x, xOk, y, yOk, c, cOk, limit, limitOk, ok⟩ := ok
  simp only [liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff] at cOk limitOk
  rw [balanceOf_of_getBalance xOk, balanceOf_of_getBalance yOk]
  unfold mergeLimit
  split at ok
  · rename_i over
    have above : ¬ x.toNat + y.toNat ≤
        preset.MAX_EFFECTIVE_BALANCE_PQ.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt] at over
      omega
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    simp [above, ok.1, ok.2]
  · rename_i within
    have below : x.toNat + y.toNat ≤
        preset.MAX_EFFECTIVE_BALANCE_PQ.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt] at within
      omega
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, applied, rfl, rfl⟩ := ok
    simp [contains, uRead, uOn, wRead, wOn, below, applied]

/-- **A move keeps the activity of every validator but its source.**

It writes the source's epochs, and only balances besides, and it keeps the slot. -/
private theorem activeAt_applyUpgradeConsolidation {s m : BeaconState preset .hegota}
    {source target i : ValidatorIndex} (ok : applyUpgradeConsolidation s source target = .ok m)
    (other : i ≠ source) : activeAt m i = activeAt s i := by
  obtain ⟨_, _, _, _, -, inc, zero, -, set⟩ := applyUpgradeConsolidation_ok ok
  obtain ⟨_, set'⟩ := increaseBalance_ok inc
  obtain ⟨_, rfl⟩ := setBalance_ok set'
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  have apart : source.toNat ≠ i.toNat := fun same => other (UInt64.toNat_inj.mp same).symm
  simp [activeAt, getCurrentEpoch, BeaconState.putValidator, BeaconState.putBalance, apart]

/-- **The merge loop is `cappedSelect`.**

The sources are distinct, and no target is a source.

Every validator that is no applied source so far is active as `active` says.

Then a successful fold applies the pairs of `cappedSelect`.

A pair applies when its target recorded a threshold, both ends are active and it fits.

Its balances are the fold of `move` over those pairs. -/
theorem foldlM_applyCappedConsolidation_eq_cappedSelect {thresholds : Std.TreeMap Nat Gwei}
    {b : ValidatorIndex → Nat} {active : ValidatorIndex → Bool} :
    ∀ {l : List (ValidatorIndex × ValidatorIndex)} {s s' : BeaconState preset .hegota}
      {acc acc' : List (ValidatorIndex × ValidatorIndex)},
      ((acc ++ l).map Prod.fst).Nodup → (∀ q ∈ acc ++ l, q.2 ∉ (acc ++ l).map Prod.fst) →
      balanceOf s = acc.foldl move b → (∀ i ∉ acc.map Prod.fst, activeAt s i = active i) →
      l.foldlM (applyCappedConsolidation thresholds) (s, acc) = .ok (s', acc') →
      acc' = cappedSelect b (fun q => thresholds.contains q.2.toNat && active q.1 && active q.2)
          (mergeLimit preset) acc l ∧
        balanceOf s' = acc'.foldl move b
  | [], s, s', acc, acc', _, _, start, _, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨rfl, start⟩
  | p :: l, s, s', acc, acc', sources, terminal, start, act, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨m, macc⟩, step, rest⟩ := ok
    have step := applyCappedConsolidation_step step
    have accSources : (acc.map Prod.fst).Nodup := by
      simp only [List.map_append] at sources
      exact (List.nodup_append.mp sources).1
    have accTerminal : ∀ q ∈ acc, q.2 ∉ acc.map Prod.fst := fun q member named =>
      terminal q (List.mem_append_left _ member)
        (by simp only [List.map_append]; exact List.mem_append_left _ named)
    have pIn : p ∈ acc ++ p :: l := by simp
    -- The source is in no pair of `acc`, as a source or a target.
    have sourceFresh : p.1 ∉ acc.map Prod.fst := by
      simp only [List.map_append, List.map_cons] at sources
      exact fun named => (List.nodup_append.mp sources).2.2 _ named _ List.mem_cons_self rfl
    have sourceNoInflow : inflow b acc p.1 = 0 := by
      unfold inflow
      rw [List.filter_eq_nil_iff.mpr fun q member => by
        simp only [decide_eq_true_eq]
        intro same
        exact terminal q (List.mem_append_left _ member)
          (by rw [same]; exact List.mem_map_of_mem pIn)]
      rfl
    have targetFresh : p.2 ∉ acc.map Prod.fst := fun named =>
      terminal p pIn (by simp only [List.map_append]; exact List.mem_append_left _ named)
    have readSource : balanceOf s p.1 = b p.1 := by
      rw [start, foldl_move_apply accSources accTerminal]
      simp [sourceFresh, sourceNoInflow]
    have readTarget : balanceOf s p.2 = b p.2 + inflow b acc p.2 := by
      rw [start, foldl_move_apply accSources accTerminal]
      simp [targetFresh]
    -- Neither has moved yet, so both read the activity that `active` gives.
    rw [readSource, readTarget, act p.1 sourceFresh, act p.2 targetFresh] at step
    unfold cappedSelect
    split at step
    · rename_i holds
      obtain ⟨moved, rfl⟩ := step
      have holds' : (thresholds.contains p.2.toNat && active p.1 && active p.2) = true ∧
          b p.1 + b p.2 + inflow b acc p.2 ≤ mergeLimit preset := by
        obtain ⟨contains, on1, on2, fits⟩ := holds
        exact ⟨by simp [contains, on1, on2], by omega⟩
      simp only [holds', and_self, ↓reduceIte]
      have same : acc ++ [p] ++ l = acc ++ p :: l := by simp
      refine foldlM_applyCappedConsolidation_eq_cappedSelect (by rw [same]; exact sources)
        (by rw [same]; exact terminal) ?_ (fun i fresh => ?_) rest
      · rw [balanceOf_applyUpgradeConsolidation moved, start, List.foldl_append]
        rfl
      · have notSource : i ≠ p.1 := fun same => fresh (by simp [same])
        rw [activeAt_applyUpgradeConsolidation moved notSource]
        exact act i fun named => fresh (by
          simp only [List.map_append, List.mem_append]
          exact .inl named)
    · rename_i fails
      obtain ⟨hm, hacc⟩ := step
      rw [hm, hacc] at rest
      have fails' : ¬ ((thresholds.contains p.2.toNat && active p.1 && active p.2) = true ∧
          b p.1 + b p.2 + inflow b acc p.2 ≤ mergeLimit preset) := fun h => by
        simp only [Bool.and_eq_true] at h
        exact fails ⟨h.1.1.1, h.1.1.2, h.1.2, by omega⟩
      simp only [fails', ↓reduceIte]
      have sub : (acc ++ l).Sublist (acc ++ p :: l) :=
        (List.sublist_cons_self p l).append_left acc
      exact foldlM_applyCappedConsolidation_eq_cappedSelect ((sub.map _).nodup sources)
        (fun q member named => terminal q (sub.subset member) ((sub.map _).subset named)) start
        act rest

/-! ## The pairs of the upgrade -/

/-- **Registration order.** With distinct owners, `get_consolidation_targets` follows the list.

Its pairs are the consolidation entries whose target keeps a self-registration, in list order.

The entries are those that `get_validator_pq_registrations` keeps (a38bf7c07, fork.md :81–97). -/
theorem getConsolidationTargets_eq_filter {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    getConsolidationTargets s =
      ((getValidatorPqRegistrations s).toList.filter fun r =>
          isConsolidationEntry r &&
            (upgradeValidatorRegistrations s).any (·.validatorIndex == r.targetIndex)).map
        fun r => (r.validatorIndex, r.targetIndex) := by
  unfold getConsolidationTargets
  rw [← Array.foldl_toList]
  unfold OwnersDistinct at owners
  -- The getter keeps a sublist of the registrations, so their owners stay distinct.
  replace owners : ((getValidatorPqRegistrations s).toList.map (·.validatorIndex)).Nodup := by
    rw [getValidatorPqRegistrations_eq_filter, Array.toList_filter]
    exact owners.sublist (List.filter_sublist.map _)
  suffices each : ∀ (l : List ValidatorPQRegistration)
      (acc : List (ValidatorIndex × ValidatorIndex)),
      (l.map (·.validatorIndex)).Nodup → (∀ r ∈ l, r.validatorIndex ∉ acc.map Prod.fst) →
      l.foldl (consolidationTargetStep (upgradeValidatorRegistrations s)) acc =
        acc ++ (l.filter fun r => isConsolidationEntry r &&
          (upgradeValidatorRegistrations s).any (·.validatorIndex == r.targetIndex)).map
            fun r => (r.validatorIndex, r.targetIndex) by
    simpa using each _ [] owners (by simp)
  intro l
  induction l with
  | nil => intro acc _ _; simp
  | cons r rest ih =>
    intro acc distinct fresh
    have restDistinct : (rest.map (·.validatorIndex)).Nodup := (List.nodup_cons.mp distinct).2
    have apart : ∀ r' ∈ rest, r'.validatorIndex ≠ r.validatorIndex := fun r' member same =>
      (List.nodup_cons.mp distinct).1
        (by simpa [same] using List.mem_map_of_mem (f := fun x => x.validatorIndex) member)
    have new : (acc.any fun p => p.1 == r.validatorIndex) = false := by
      rw [List.any_eq_false]
      intro p member same
      exact fresh r List.mem_cons_self (by
        rw [beq_iff_eq] at same
        exact same ▸ List.mem_map_of_mem member)
    simp only [List.foldl_cons, List.filter_cons]
    rw [consolidationTargetStep]
    by_cases entry : isConsolidationEntry r = true
    · by_cases registered : (upgradeValidatorRegistrations s).any
          (·.validatorIndex == r.targetIndex) = true
      · simp only [entry, registered, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_self, setConsolidationTarget, new, List.map_cons]
        rw [ih _ restDistinct fun r' member named => by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at named
          rcases named with old | same
          · exact fresh r' (List.mem_cons_of_mem r member) old
          · exact apart r' member same]
        simp
      · have no : (upgradeValidatorRegistrations s).any
            (·.validatorIndex == r.targetIndex) = false := Bool.eq_false_iff.mpr registered
        simp only [entry, no, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        exact ih acc restDistinct fun r' member => fresh r' (List.mem_cons_of_mem r member)
    · have no : isConsolidationEntry r = false := Bool.eq_false_iff.mpr entry
      simp only [no, Bool.not_false, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
      exact ih acc restDistinct fun r' member => fresh r' (List.mem_cons_of_mem r member)

/-- `0x01` credentials are not compounding. -/
private theorem not_compounding_of_eth1 {v : Validator}
    (eth1 : hasEth1WithdrawalCredential v = true) :
    hasCompoundingWithdrawalCredential v = false := by
  simp only [hasEth1WithdrawalCredential, beq_iff_eq] at eth1
  simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, eth1,
    beq_eq_false_iff_ne]
  decide

/-- The validator at a position after writing one, at that position or another. -/
private theorem getElem?_setValidator {b b' : BeaconState preset .hegota} {index : ValidatorIndex}
    {w : Validator} (set : b.setValidator index w = .ok b') (i : Nat) :
    b'.validators.data[i]? = if index.toNat = i then some w else b.validators.data[i]? := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  by_cases same : index.toNat = i
  · subst same; simp [BeaconState.putValidator, inside]
  · simp [BeaconState.putValidator, same]

/-- **The credential switch keeps every validator's activity.**

It writes only credentials and effective balances, so activation and exit epochs stay.

It also keeps the slot, so the epoch that `activeAt` reads stays. -/
theorem activeAt_upgradeCredentials {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds)) :
    activeAt creds = activeAt pre := by
  obtain ⟨epochs, slot, -⟩ := upgradeCredentials_invariant (targets := [])
    (fun b => ∀ j : Nat,
      (b.validators.data[j]?).map (fun v => (v.activationEpoch, v.exitEpoch)) =
        (pre.validators.data[j]?).map fun v => (v.activationEpoch, v.exitEpoch))
    (fun b i v w b' _ held vOk set ⟨⟨wEq, _⟩, _⟩ j => by
      rw [getValidator_eq_ok_iff] at vOk
      rw [getElem?_setValidator set j]
      split
      · rename_i same
        subst same
        rw [← held, vOk]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        rw [wEq]
        exact ⟨rfl, rfl⟩
      · exact held j)
    (fun _ => rfl) ok
  funext i
  have h := epochs i.toNat
  unfold activeAt
  rw [show getCurrentEpoch creds = getCurrentEpoch pre by simp [getCurrentEpoch, slot]]
  revert h
  cases creds.validators.data[i.toNat]? <;> cases pre.validators.data[i.toNat]? <;>
    simp_all [isActiveValidator]

/-- The first loop over registrations of distinct positions, none of them recorded yet.

It leaves every other position as it was.

It records a registration's position exactly when that validator is compounding after its switch.
-/
private theorem foldlM_upgradeCredentialsStep_contains :
    ∀ {l : List ValidatorPQRegistration} {b b' : BeaconState preset .hegota}
      {th th' : Std.TreeMap Nat Gwei},
      (l.map (·.validatorIndex.toNat)).Nodup →
      (∀ r ∈ l, th.contains r.validatorIndex.toNat = false) →
      l.foldlM upgradeCredentialsStep (b, th) = .ok (b', th') →
      (∀ i, (∀ r ∈ l, r.validatorIndex.toNat ≠ i) →
        th'.contains i = th.contains i ∧ b'.validators.data[i]? = b.validators.data[i]?) ∧
      (∀ r ∈ l, (th'.contains r.validatorIndex.toNat = true ↔
        ∃ v, b'.validators.data[r.validatorIndex.toNat]? = some v ∧
          hasCompoundingWithdrawalCredential v = true))
  | [], b, b', th, th', _, _, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp
  | r :: rest, b, b', th, th', distinct, fresh, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨b1, th1⟩, step, rest'⟩ := ok
    have restDistinct := (List.nodup_cons.mp distinct).2
    have apart : ∀ r' ∈ rest, r'.validatorIndex.toNat ≠ r.validatorIndex.toNat :=
      fun r' member same => (List.nodup_cons.mp distinct).1 (by
        simpa [same] using List.mem_map_of_mem (f := fun x : ValidatorPQRegistration =>
          x.validatorIndex.toNat) member)
    have freshR := fresh r List.mem_cons_self
    obtain ⟨v, t, vOk, -, cases⟩ := upgradeCredentialsStep_ok step
    rw [getValidator_eq_ok_iff] at vOk
    -- After the step, other positions are as before, and `r`'s is recorded iff compounding.
    have other : ∀ i, r.validatorIndex.toNat ≠ i →
        th1.contains i = th.contains i ∧ b1.validators.data[i]? = b.validators.data[i]? := by
      intro i ne
      rcases cases with ⟨-, -, rfl, rfl⟩ | ⟨-, switched, kept, rfl⟩
      · exact ⟨rfl, rfl⟩
      · refine ⟨?_, ?_⟩
        · split <;> simp [Std.TreeMap.contains_insert, ne]
        · cases eth1 : hasEth1WithdrawalCredential v
          · rw [kept eth1]
          · rw [getElem?_setValidator (switched eth1)]
            simp [ne]
    have own : th1.contains r.validatorIndex.toNat = true ↔
        ∃ w, b1.validators.data[r.validatorIndex.toNat]? = some w ∧
          hasCompoundingWithdrawalCredential w = true := by
      rcases cases with ⟨eth1, -, rfl, rfl⟩ | ⟨-, switched, kept, rfl⟩
      · simp [freshR, vOk, not_compounding_of_eth1 eth1]
      · have at1 : b1.validators.data[r.validatorIndex.toNat]? =
            some (upgradeCompoundingCredentials v) := by
          cases eth1 : hasEth1WithdrawalCredential v
          · rw [kept eth1, vOk]
            simp [upgradeCompoundingCredentials, eth1]
          · rw [getElem?_setValidator (switched eth1)]
            simp
        split <;> simp_all [Std.TreeMap.contains_insert]
    have freshRest : ∀ r' ∈ rest, th1.contains r'.validatorIndex.toNat = false := fun r' member =>
      ((other _ (apart r' member).symm).1).trans (fresh r' (List.mem_cons_of_mem r member))
    obtain ⟨keep, record⟩ := foldlM_upgradeCredentialsStep_contains restDistinct freshRest rest'
    refine ⟨fun i none => ?_, fun r' member => ?_⟩
    · obtain ⟨c1, v1⟩ := other i (none r List.mem_cons_self)
      obtain ⟨c2, v2⟩ := keep i fun r' member => none r' (List.mem_cons_of_mem r member)
      exact ⟨c2.trans c1, v2.trans v1⟩
    · rcases List.mem_cons.mp member with rfl | later
      · obtain ⟨c2, v2⟩ := keep r'.validatorIndex.toNat fun x member => apart x member
        rw [c2, v2]
        exact own
      · exact record r' later

/-- **A target recorded a threshold exactly when it is compounding after the credential switch.**

With distinct owners, the first loop records exactly the positions of some validators.

They keep a self-registration, and have compounding credentials after the loop. -/
theorem upgradeCredentials_contains_iff {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (owners : OwnersDistinct pre (by decide))
    (ok : upgradeCredentials pre = .ok (creds, thresholds)) (i : Nat) :
    thresholds.contains i = true ↔
      (∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = i) ∧
        ∃ v, creds.validators.data[i]? = some v ∧ hasCompoundingWithdrawalCredential v = true := by
  unfold upgradeCredentials at ok
  rw [← Array.foldlM_toList] at ok
  have sub : ((upgradeValidatorRegistrations pre).toList.map (·.validatorIndex)).Sublist
      ((pre.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)) := by
    rw [upgradeValidatorRegistrations_eq_filter, Array.toList_filter]
    exact List.filter_sublist.map _
  have distinct : ((upgradeValidatorRegistrations pre).toList.map
      (·.validatorIndex.toNat)).Nodup := by
    have := List.Pairwise.map (R := fun a b : UInt64 => a ≠ b) (S := fun a b : Nat => a ≠ b)
      UInt64.toNat (fun a b ne same => ne (UInt64.toNat_inj.mp same)) (sub.nodup owners)
    simpa [List.map_map, Function.comp_def, List.Nodup] using this
  obtain ⟨keep, record⟩ := foldlM_upgradeCredentialsStep_contains distinct (by simp) ok
  by_cases listed : ∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = i
  · obtain ⟨r, member, rfl⟩ := listed
    rw [record r (Array.mem_toList_iff.mpr member)]
    exact ⟨fun h => ⟨⟨r, member, rfl⟩, h⟩, fun h => h.2⟩
  · have none : ∀ r ∈ (upgradeValidatorRegistrations pre).toList, r.validatorIndex.toNat ≠ i :=
      fun r member same => listed ⟨r, Array.mem_toList_iff.mp member, same⟩
    rw [(keep i none).1]
    simp only [Std.TreeMap.contains_emptyc, Bool.false_eq_true, false_iff]
    exact fun h => listed h.1

/-- **The upgrade applies the pairs of `cappedSelect`.**

It takes distinct owners and a successful `process_validator_pq_registrations`.

The pass applies the pairs that `cappedSelect` applies, in registration order.

Its targets are those that recorded a threshold in the credential switch.

Its source and target are both active at the Heze epoch (fe6624861).

Its limit is `MAX_EFFECTIVE_BALANCE_PQ + EFFECTIVE_BALANCE_INCREMENT`, as `mergeLimit`. -/
theorem appliedConsolidations_eq_cappedSelect {pre merged creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (owners : OwnersDistinct pre (by decide))
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    appliedConsolidations pre =
      cappedSelect (balanceOf pre)
        (fun q => thresholds.contains q.2.toNat && activeAt pre q.1 && activeAt pre q.2)
        (mergeLimit preset) [] (getConsolidationTargets pre) := by
  obtain ⟨out, ok⟩ := mergeConsolidationRegistrations_eq_ok.mp ok
  unfold processValidatorPqRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨⟨creds', thresholds'⟩, credsOk', ⟨first, applied⟩, fold, -⟩ := ok
  rw [credsOk] at credsOk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj credsOk')
  have named : appliedConsolidations pre = applied := by
    simp only [appliedConsolidations, credsOk, fold]
  obtain ⟨-, -, targets, -, balances, -⟩ := upgradeCredentials_frame credsOk
  rw [targets] at fold
  have start : balanceOf creds = ([] : List (ValidatorIndex × ValidatorIndex)).foldl move
      (balanceOf pre) := by
    funext i
    simp [balanceOf, balances]
  obtain ⟨eq, -⟩ := foldlM_applyCappedConsolidation_eq_cappedSelect
    (by simpa using getConsolidationTargets_sources_nodup pre)
    (by simpa using getConsolidationTargets_target_not_mem_sources owners) start
    (fun i _ => congrFun (activeAt_upgradeCredentials credsOk) i) fold
  rw [named, eq]

/-- **Applied iff, at the upgrade.** It takes distinct owners and a successful pass.

An eligible pair (S, T) applies exactly when three things hold.

T keeps a self-registration and is compounding after the credential switch.

S and T are both active at the Heze epoch.

The balances of S, of T and of the sources applied into T before it are at most `mergeLimit`.

The pairs applied before it are `cappedSelect` over the eligible pairs before it. -/
theorem mem_appliedConsolidations_iff {pre merged creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (owners : OwnersDistinct pre (by decide))
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    {before after : List (ValidatorIndex × ValidatorIndex)} {source target : ValidatorIndex}
    (split : getConsolidationTargets pre = before ++ (source, target) :: after) :
    (source, target) ∈ appliedConsolidations pre ↔
      ((∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = target.toNat) ∧
          ∃ v, creds.validators.data[target.toNat]? = some v ∧
            hasCompoundingWithdrawalCredential v = true) ∧
        activeAt pre source = true ∧ activeAt pre target = true ∧
        balanceOf pre source + balanceOf pre target +
            inflow (balanceOf pre) (cappedSelect (balanceOf pre)
              (fun q => thresholds.contains q.2.toNat && activeAt pre q.1 && activeAt pre q.2)
              (mergeLimit preset) [] before) target ≤
          mergeLimit preset := by
  have sources := getConsolidationTargets_sources_nodup pre
  rw [split] at sources
  rw [appliedConsolidations_eq_cappedSelect owners credsOk ok, split,
    mem_cappedSelect_iff _ _ _ sources]
  simp only [Bool.and_eq_true, upgradeCredentials_contains_iff owners credsOk, and_assoc]

/-- **Order corollary for the merge loop.** Take two successful folds from one state.

Their lists keep each target's own sources in the same order.

Then they apply the same pairs, up to order, and leave the same balances. -/
theorem foldlM_applyCappedConsolidation_interleave {thresholds : Std.TreeMap Nat Gwei}
    {s first second : BeaconState preset .hegota}
    {l₁ l₂ a₁ a₂ : List (ValidatorIndex × ValidatorIndex)}
    (sources : (l₁.map Prod.fst).Nodup) (terminal : ∀ q ∈ l₁, q.2 ∉ l₁.map Prod.fst)
    (same : ∀ t, l₁.filter (fun q => decide (q.2 = t)) = l₂.filter fun q => decide (q.2 = t))
    (ok₁ : l₁.foldlM (applyCappedConsolidation thresholds) (s, []) = .ok (first, a₁))
    (ok₂ : l₂.foldlM (applyCappedConsolidation thresholds) (s, []) = .ok (second, a₂)) :
    a₁.Perm a₂ ∧ balanceOf first = balanceOf second := by
  -- Lists with the same pairs into each target are permutations of each other.
  have perm : l₁.Perm l₂ := by
    rw [List.perm_iff_count]
    intro p
    rw [← List.count_filter (p := fun q => decide (q.2 = p.2)) (by simp), same p.2,
      List.count_filter (by simp)]
  have sources₂ : (l₂.map Prod.fst).Nodup := (perm.map _).nodup_iff.mp sources
  have terminal₂ : ∀ q ∈ l₂, q.2 ∉ l₂.map Prod.fst := fun q member named =>
    terminal q (perm.mem_iff.mpr member) ((perm.map _).mem_iff.mpr named)
  have start : balanceOf s = ([] : List (ValidatorIndex × ValidatorIndex)).foldl move
      (balanceOf s) := rfl
  obtain ⟨eq₁, bal₁⟩ := foldlM_applyCappedConsolidation_eq_cappedSelect (b := balanceOf s)
    (active := activeAt s) (by simpa using sources) (by simpa using terminal) start
    (fun _ _ => rfl) ok₁
  obtain ⟨eq₂, bal₂⟩ := foldlM_applyCappedConsolidation_eq_cappedSelect (b := balanceOf s)
    (active := activeAt s) (by simpa using sources₂) (by simpa using terminal₂) start
    (fun _ _ => rfl) ok₂
  have applied : a₁.Perm a₂ := by
    rw [eq₁, eq₂]
    exact cappedSelect_perm_of_filter _ _ _ same
  obtain ⟨new, sub, newEq⟩ := cappedSelect_eq_append (balanceOf s)
    (fun q => thresholds.contains q.2.toNat && activeAt s q.1 && activeAt s q.2)
    (mergeLimit preset) [] l₁
  rw [← eq₁, List.nil_append] at newEq
  subst newEq
  refine ⟨applied, ?_⟩
  rw [bal₁, bal₂]
  exact foldl_move_perm applied ((sub.map _).nodup sources)
    (fun q member named => terminal q (sub.subset member) ((sub.map _).subset named))

/-! ## The order witness -/

/-- The starting balances of the witness, in Gwei.

Target 1 holds 8,191 ETH, and sources 2 and 3 hold 2 ETH and 1 ETH. -/
def witnessBalance (i : ValidatorIndex) : Nat :=
  if i = 1 then 8191 * 10 ^ 9 else if i = 2 then 2 * 10 ^ 9 else if i = 3 then 10 ^ 9 else 0

/-- The limit of the merge loop is 8,193 ETH on both presets. -/
theorem mergeLimit_presets :
    mergeLimit Preset.mainnet = 8193 * 10 ^ 9 ∧ mergeLimit Preset.minimal = 8193 * 10 ^ 9 := by
  decide

/-- **The applied pairs depend on the order.** Only the first of the two sources applies.

So the target ends with 8,193 ETH in one order and 8,192 ETH in the other.

The applied pairs are not independent of an arbitrary permutation. -/
theorem cappedSelect_order_witness :
    cappedSelect witnessBalance (fun _ => true) (8193 * 10 ^ 9) [] [(2, 1), (3, 1)] = [(2, 1)] ∧
      cappedSelect witnessBalance (fun _ => true) (8193 * 10 ^ 9) [] [(3, 1), (2, 1)] =
        [(3, 1)] ∧
      [((2 : ValidatorIndex), (1 : ValidatorIndex))].foldl move witnessBalance 1 =
        8193 * 10 ^ 9 ∧
      [((3 : ValidatorIndex), (1 : ValidatorIndex))].foldl move witnessBalance 1 =
        8192 * 10 ^ 9 := by
  decide

end EthLib.Consensus.MassConsolidation
