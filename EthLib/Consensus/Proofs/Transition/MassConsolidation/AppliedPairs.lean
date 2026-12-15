module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Bridge
import Mathlib.Data.List.Induction

/-!
# Which consolidations the PQ upgrade applies, and in which order

The merge loop of `process_validator_pq_registrations` is at b2ac52cef.

It reads the pairs of `get_consolidation_targets` in registration order.

A pair applies when its target is compounding after the credential switch.

Its source and its target must be active at the upgrade epoch (fe6624861).

Its target must also be below `MAX_EFFECTIVE_BALANCE_PQ`, counting what it has received.

The pair then moves the source's balance, or the target's room below the cap if smaller.

`cappedSelect` is that loop on natural balances, with the cap as a parameter.

`appliedTransfers_eq_cappedSelect` shows that the library's pass applies exactly its transfers.

That pass is the port of task 382's second part; these facts claim nothing beyond it.

`cappedSelect_filter` shows that a target's pairs depend only on that target's own sources.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

open Base

variable {preset : Preset}

/-! ## The merge loop on natural balances -/

/-- An applied transfer on natural balances: its source, its target and the amount moved. -/
abbrev Transfer := ValidatorIndex × ValidatorIndex × Nat

/-- The pair of a transfer: its source and its target. -/
def Transfer.pair (e : Transfer) : ValidatorIndex × ValidatorIndex := (e.1, e.2.1)

/-- The merge loop on balances `b`, from the transfers `acc`, over the pairs `l` (b2ac52cef).

A pair applies when `eligible` holds for it and its target is below `cap`.

The target's balance counts the amounts moved into it so far.

It moves the source's balance, or the target's room below `cap` if smaller. -/
def cappedSelect (b : ValidatorIndex → Nat) (eligible : ValidatorIndex × ValidatorIndex → Bool)
    (cap : Nat) : List Transfer → List (ValidatorIndex × ValidatorIndex) → List Transfer
  | acc, [] => acc
  | acc, p :: l =>
    if eligible p = true ∧ b p.2 + inflowOf acc p.2 < cap then
      cappedSelect b eligible cap
        (acc ++ [(p.1, p.2, min (b p.1) (cap - (b p.2 + inflowOf acc p.2)))]) l
    else cappedSelect b eligible cap acc l

/-- The loop keeps the transfers so far, and appends transfers of some of `l`, in order. -/
theorem cappedSelect_eq_append (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (cap : Nat) :
    ∀ (acc : List Transfer) (l : List (ValidatorIndex × ValidatorIndex)),
      ∃ new : List Transfer, (new.map Transfer.pair).Sublist l ∧
        cappedSelect b eligible cap acc l = acc ++ new
  | acc, [] => ⟨[], .slnil, by simp [cappedSelect]⟩
  | acc, p :: l => by
    unfold cappedSelect
    split
    · obtain ⟨new, sub, eq⟩ := cappedSelect_eq_append b eligible cap _ l
      refine ⟨(p.1, p.2, min (b p.1) (cap - (b p.2 + inflowOf acc p.2))) :: new,
        sub.cons_cons p, by rw [eq]; simp⟩
    · obtain ⟨new, sub, eq⟩ := cappedSelect_eq_append b eligible cap acc l
      exact ⟨new, sub.cons p, eq⟩

/-- Running the loop over two lists in turn is running it over their concatenation. -/
theorem cappedSelect_append (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (cap : Nat) :
    ∀ (acc : List Transfer) (first second : List (ValidatorIndex × ValidatorIndex)),
      cappedSelect b eligible cap acc (first ++ second) =
        cappedSelect b eligible cap (cappedSelect b eligible cap acc first) second
  | acc, [], second => rfl
  | acc, p :: first, second => by
    simp only [List.cons_append, cappedSelect]
    split <;> exact cappedSelect_append b eligible cap _ first second

/-- Only the transfers into `x` count towards the inflow at `x`. -/
private theorem inflowOf_filter (acc : List Transfer) (x : ValidatorIndex) :
    inflowOf (acc.filter fun q => decide (q.2.1 = x)) x = inflowOf acc x := by
  unfold inflowOf
  rw [List.filter_filter]
  simp

/-- **A target's transfers depend only on its own sources, in their order.**

The transfers that the loop applies into `t` are those it applies on the pairs into `t` alone.

The amounts read only the source's balance and the target's inflow, so they agree too. -/
theorem cappedSelect_filter (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (cap : Nat) (t : ValidatorIndex) :
    ∀ (acc : List Transfer) (l : List (ValidatorIndex × ValidatorIndex)),
      (cappedSelect b eligible cap acc l).filter (fun q => decide (q.2.1 = t)) =
        cappedSelect b eligible cap (acc.filter fun q => decide (q.2.1 = t))
          (l.filter fun q => decide (q.2 = t))
  | acc, [] => by simp [cappedSelect]
  | acc, p :: l => by
    by_cases into : p.2 = t
    · subst into
      simp only [cappedSelect, List.filter_cons, decide_true, ↓reduceIte, inflowOf_filter]
      split
      · rw [cappedSelect_filter b eligible cap p.2 _ l]
        simp
      · exact cappedSelect_filter b eligible cap p.2 acc l
    · simp only [cappedSelect, List.filter_cons, into, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      split
      · rw [cappedSelect_filter b eligible cap t _ l]
        simp [into]
      · exact cappedSelect_filter b eligible cap t acc l

/-- **Order corollary.** Two lists that keep each target's sources in order agree.

They apply the same transfers, with the same amounts.

The transfers are a permutation of each other. -/
theorem cappedSelect_perm_of_filter (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (cap : Nat)
    {l₁ l₂ : List (ValidatorIndex × ValidatorIndex)}
    (same : ∀ t, l₁.filter (fun q => decide (q.2 = t)) = l₂.filter fun q => decide (q.2 = t)) :
    (cappedSelect b eligible cap [] l₁).Perm (cappedSelect b eligible cap [] l₂) := by
  rw [List.perm_iff_count]
  intro e
  have one := cappedSelect_filter b eligible cap e.2.1 [] l₁
  have two := cappedSelect_filter b eligible cap e.2.1 [] l₂
  rw [same e.2.1] at one
  rw [← List.count_filter (p := fun q => decide (q.2.1 = e.2.1)) (by simp), one, ← two,
    List.count_filter (by simp)]

/-- **Applied iff.** Take distinct sources. The pair `p` applies with amount `a` exactly when:

`eligible` holds, its target is below `cap` after the earlier transfers, and `a` is the fill. -/
theorem mem_cappedSelect_iff (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (cap : Nat)
    {before after : List (ValidatorIndex × ValidatorIndex)}
    {p : ValidatorIndex × ValidatorIndex} {a : Nat}
    (sources : ((before ++ p :: after).map Prod.fst).Nodup) :
    (p.1, p.2, a) ∈ cappedSelect b eligible cap [] (before ++ p :: after) ↔
      eligible p = true ∧
        b p.2 + inflowOf (cappedSelect b eligible cap [] before) p.2 < cap ∧
        a = min (b p.1) (cap - (b p.2 + inflowOf (cappedSelect b eligible cap [] before) p.2)) := by
  rw [cappedSelect_append]
  obtain ⟨earlier, earlierSub, earlierEq⟩ := cappedSelect_eq_append b eligible cap [] before
  simp only [List.nil_append] at earlierEq
  simp only [List.map_append, List.map_cons] at sources
  have notBefore : ∀ x, (p.1, p.2, x) ∉ earlier := fun x member =>
    (List.nodup_append.mp sources).2.2 _
      (List.mem_map_of_mem (f := Prod.fst) (earlierSub.subset
        (List.mem_map_of_mem (f := Transfer.pair) member))) _ List.mem_cons_self rfl
  have notAfter : ∀ q ∈ after, q.1 ≠ p.1 := fun q member same =>
    (List.nodup_cons.mp (List.nodup_append.mp sources).2.1).1 (same ▸ List.mem_map_of_mem member)
  rw [earlierEq]
  unfold cappedSelect
  split
  · rename_i holds
    obtain ⟨new, newSub, newEq⟩ := cappedSelect_eq_append b eligible cap _ after
    rw [newEq]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((old | same) | late)
      · exact absurd old (notBefore a)
      · simp only [Prod.mk.injEq, true_and] at same
        exact ⟨holds.1, holds.2, same⟩
      · exact absurd rfl
          (notAfter _ (newSub.subset (List.mem_map_of_mem (f := Transfer.pair) late)))
    · rintro ⟨-, -, rfl⟩
      exact .inl (.inr rfl)
  · rename_i fails
    obtain ⟨new, newSub, newEq⟩ := cappedSelect_eq_append b eligible cap earlier after
    simp only [newEq, List.mem_append]
    constructor
    · rintro (old | late)
      · exact absurd old (notBefore a)
      · exact absurd rfl
          (notAfter _ (newSub.subset (List.mem_map_of_mem (f := Transfer.pair) late)))
    · rintro ⟨e, lt, -⟩
      exact absurd ⟨e, lt⟩ fails

/-! ## The merge loop of the upgrade is `cappedSelect` -/

/-- The cap of the merge loop, `MAX_EFFECTIVE_BALANCE_PQ` (b2ac52cef). -/
def mergeCap (preset : Preset) : Nat :=
  preset.MAX_EFFECTIVE_BALANCE_PQ.toNat

/-- A balance that `getBalance` reads is `balanceOf`. -/
private theorem balanceOf_of_getBalance {s : BeaconState preset .hegota} {i : ValidatorIndex}
    {x : Gwei} (read : getBalance s i = .ok x) : balanceOf s i = x.toNat := by
  rw [getBalance_eq_getBalanceAt, getBalanceAt_eq_ok_iff] at read
  simp [balanceOf, read]

/-- Whether validator `i` of `s` is active at the current epoch of `s`, `false` past the registry.
-/
def activeAt (s : BeaconState preset .hegota) (i : ValidatorIndex) : Bool :=
  (s.validators.data[i.toNat]?).any fun v => isActiveValidator v (getCurrentEpoch s)

/-- One successful pass of the merge loop, on natural balances and activity.

It applies the pair when its target recorded a threshold and both ends are active.

The target must also be below the cap.

The amount is then the fill. -/
private theorem applyCappedConsolidation_step {thresholds : Std.TreeMap Nat Gwei}
    {s s' : BeaconState preset .hegota} {acc acc' : List (ValidatorIndex × ValidatorIndex × Gwei)}
    {p : ValidatorIndex × ValidatorIndex}
    (ok : applyCappedConsolidation thresholds (s, acc) p = .ok (s', acc')) :
    if thresholds.contains p.2.toNat = true ∧ activeAt s p.1 = true ∧ activeAt s p.2 = true ∧
        balanceOf s p.2 < mergeCap preset then
      ∃ amount : Gwei, amount.toNat = min (balanceOf s p.1) (mergeCap preset - balanceOf s p.2) ∧
        applyUpgradeConsolidation s p.1 p.2 amount = .ok s' ∧ acc' = acc ++ [(p.1, p.2, amount)]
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
  obtain ⟨tb, tbOk, ok⟩ := ok
  rw [balanceOf_of_getBalance tbOk]
  unfold mergeCap
  split at ok
  · rename_i full
    have above : ¬ tb.toNat < preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
      rw [← UInt64.lt_iff_toNat_lt]; exact UInt64.not_lt.mpr full
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp [above]
  · rename_i below
    have below' : tb.toNat < preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
      rw [← UInt64.lt_iff_toNat_lt]; exact UInt64.not_le.mp below
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨sb, sbOk, _, applied, rfl, rfl⟩ := ok
    rw [ite_eq_left_of_eq_true _ _
      (eq_true ⟨contains, by rw [uRead]; exact uOn, by rw [wRead]; exact wOn, below'⟩)]
    refine ⟨_, ?_, applied, rfl⟩
    have minNat : ∀ x y : UInt64, (min x y).toNat = min x.toNat y.toNat := fun x y => by
      rw [UInt64.min_def]
      split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega
    rw [balanceOf_of_getBalance sbOk, minNat,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt (UInt64.not_le.mp below))]

/-- **A transfer keeps the activity of every validator but its source.**

It writes only the source's record, and balances besides, and it keeps the slot. -/
private theorem activeAt_applyUpgradeConsolidation {s m : BeaconState preset .hegota}
    {source target i : ValidatorIndex} {amount : Gwei}
    (ok : applyUpgradeConsolidation s source target amount = .ok m)
    (other : i ≠ source) : activeAt m i = activeAt s i := by
  obtain ⟨_, _, _, _, inc, dec, -, -, -, set⟩ := applyUpgradeConsolidation_ok ok
  obtain ⟨_, set'⟩ := increaseBalance_ok inc
  obtain ⟨_, rfl⟩ := setBalance_ok set'
  unfold decreaseBalance at dec
  simp only [bind_ok_iff] at dec
  obtain ⟨_, -, zero⟩ := dec
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  have apart : source.toNat ≠ i.toNat := fun same => other (UInt64.toNat_inj.mp same).symm
  simp [activeAt, getCurrentEpoch, BeaconState.putValidator, BeaconState.putBalance, apart]

/-- The pairs of a list of executable transfers. -/
def transferPairs (acc : List (ValidatorIndex × ValidatorIndex × Gwei)) :
    List (ValidatorIndex × ValidatorIndex) :=
  acc.map fun t => (t.1, t.2.1)

/-- **The merge loop is `cappedSelect`** (b2ac52cef).

The sources of the transfers so far and of the pairs left are distinct, and no target is a source.

Every validator that is no source so far is active as `active` says.

Then a successful fold applies the transfers of `cappedSelect`, amounts included.

A pair applies when its target recorded a threshold and both ends are active.

Its target must also be below `MAX_EFFECTIVE_BALANCE_PQ`.

Its balances are the fold of `transfer` over those transfers. -/
theorem foldlM_applyCappedConsolidation_eq_cappedSelect {thresholds : Std.TreeMap Nat Gwei}
    {b : ValidatorIndex → Nat} {active : ValidatorIndex → Bool} :
    ∀ {l : List (ValidatorIndex × ValidatorIndex)} {s s' : BeaconState preset .hegota}
      {acc acc' : List (ValidatorIndex × ValidatorIndex × Gwei)},
      ((transferPairs acc ++ l).map Prod.fst).Nodup →
      (∀ q ∈ transferPairs acc ++ l, q.2 ∉ (transferPairs acc ++ l).map Prod.fst) →
      balanceOf s = (acc.map transferEvent).foldl transfer b →
      (∀ i ∉ (transferPairs acc).map Prod.fst, activeAt s i = active i) →
      l.foldlM (applyCappedConsolidation thresholds) (s, acc) = .ok (s', acc') →
      acc'.map transferEvent =
          cappedSelect b (fun q => thresholds.contains q.2.toNat && active q.1 && active q.2)
            (mergeCap preset) (acc.map transferEvent) l ∧
        balanceOf s' = (acc'.map transferEvent).foldl transfer b
  | [], s, s', acc, acc', _, _, start, _, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨rfl, start⟩
  | p :: l, s, s', acc, acc', sources, terminal, start, act, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨m, macc⟩, step, rest⟩ := ok
    have step := applyCappedConsolidation_step step
    -- The events so far have distinct sources, and none of their targets is a source.
    have pairsEv : (acc.map transferEvent).map (fun e => (e.1, e.2.1)) = transferPairs acc := by
      simp [transferPairs, transferEvent, List.map_map, Function.comp_def]
    have firstsEv : (acc.map transferEvent).map Prod.fst = (transferPairs acc).map Prod.fst := by
      rw [← pairsEv]; simp [List.map_map, Function.comp_def]
    have accSources : ((acc.map transferEvent).map Prod.fst).Nodup := by
      rw [firstsEv]
      simp only [List.map_append] at sources
      exact (List.nodup_append.mp sources).1
    have pIn : p ∈ transferPairs acc ++ p :: l := by simp
    have accTerminal : ∀ e ∈ acc.map transferEvent,
        e.2.1 ∉ (acc.map transferEvent).map Prod.fst := fun e member named => by
      rw [firstsEv] at named
      have pair : (e.1, e.2.1) ∈ transferPairs acc := by
        rw [← pairsEv]; exact List.mem_map_of_mem member
      exact terminal _ (List.mem_append_left _ pair)
        (by simp only [List.map_append]; exact List.mem_append_left _ named)
    -- The source is in no transfer so far, as a source or a target.
    have sourceFresh : p.1 ∉ (transferPairs acc).map Prod.fst := by
      simp only [List.map_append, List.map_cons] at sources
      exact fun named => (List.nodup_append.mp sources).2.2 _ named _ List.mem_cons_self rfl
    have targetFresh : p.2 ∉ (transferPairs acc).map Prod.fst := fun named =>
      terminal p pIn (by simp only [List.map_append]; exact List.mem_append_left _ named)
    have noOut : ∀ y, y ∉ (transferPairs acc).map Prod.fst →
        outflowOf (acc.map transferEvent) y = 0 := by
      intro y absent
      unfold outflowOf
      rw [List.filter_eq_nil_iff.mpr fun e member => by
        simp only [decide_eq_true_eq]
        intro same
        exact absent (by rw [← firstsEv, ← same]; exact List.mem_map_of_mem member)]
      rfl
    have sourceNoIn : inflowOf (acc.map transferEvent) p.1 = 0 := by
      unfold inflowOf
      rw [List.filter_eq_nil_iff.mpr fun e member => by
        simp only [decide_eq_true_eq]
        intro same
        have pair : (e.1, e.2.1) ∈ transferPairs acc := by
          rw [← pairsEv]; exact List.mem_map_of_mem member
        exact terminal _ (List.mem_append_left _ pair) (by
          rw [show (e.1, e.2.1).2 = p.1 from same]
          exact List.mem_map_of_mem pIn)]
      rfl
    have readSource : balanceOf s p.1 = b p.1 := by
      rw [start, foldl_transfer_apply b accSources accTerminal, sourceNoIn, noOut p.1 sourceFresh]
      rfl
    have readTarget : balanceOf s p.2 = b p.2 + inflowOf (acc.map transferEvent) p.2 := by
      rw [start, foldl_transfer_apply b accSources accTerminal, noOut p.2 targetFresh]
      rfl
    -- Neither has moved yet, so both read the activity that `active` gives.
    rw [readSource, readTarget, act p.1 sourceFresh, act p.2 targetFresh] at step
    unfold cappedSelect
    split at step
    · rename_i holds
      obtain ⟨amount, amountEq, moved, rfl⟩ := step
      have holds' : (thresholds.contains p.2.toNat && active p.1 && active p.2) = true ∧
          b p.2 + inflowOf (acc.map transferEvent) p.2 < mergeCap preset := by
        obtain ⟨contains, on1, on2, fits⟩ := holds
        exact ⟨by simp [contains, on1, on2], fits⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true holds')]
      have event : transferEvent (p.1, p.2, amount) =
          (p.1, p.2,
            min (b p.1) (mergeCap preset - (b p.2 + inflowOf (acc.map transferEvent) p.2))) := by
        simp [transferEvent, amountEq]
      have same :
          transferPairs (acc ++ [(p.1, p.2, amount)]) ++ l = transferPairs acc ++ p :: l := by
        simp [transferPairs]
      have ih := foldlM_applyCappedConsolidation_eq_cappedSelect (b := b) (active := active)
        (by rw [same]; exact sources)
        (by rw [same]; exact terminal) ?_ (fun i fresh => ?_) rest
      · simpa [List.map_append, event] using ih
      · rw [balanceOf_applyUpgradeConsolidation moved, start, List.map_append, List.foldl_append]
        rfl
      · have notSource : i ≠ p.1 := fun same => fresh (by simp [transferPairs, same])
        rw [activeAt_applyUpgradeConsolidation moved notSource]
        exact act i fun named => fresh (by
          simp only [transferPairs, List.map_append, List.map_map, List.mem_append] at named ⊢
          exact .inl named)
    · rename_i fails
      obtain ⟨hm, hacc⟩ := step
      rw [hm, hacc] at rest
      have fails' : ¬ ((thresholds.contains p.2.toNat && active p.1 && active p.2) = true ∧
          b p.2 + inflowOf (acc.map transferEvent) p.2 < mergeCap preset) := fun h => by
        simp only [Bool.and_eq_true] at h
        exact fails ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false fails')]
      have sub : (transferPairs acc ++ l).Sublist (transferPairs acc ++ p :: l) :=
        (List.sublist_cons_self p l).append_left _
      exact foldlM_applyCappedConsolidation_eq_cappedSelect (b := b) (active := active)
        ((sub.map _).nodup sources)
        (fun q member named => terminal q (sub.subset member) ((sub.map _).subset named)) start
        act rest

/-! ## The pairs of the upgrade -/

/-- **Registration order.** With distinct owners, `get_consolidation_targets` follows the list.

Its pairs are the consolidation entries whose target keeps a self-registration, in list order. -/
theorem getConsolidationTargets_eq_filter {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    getConsolidationTargets s =
      ((s.validatorPqRegistrations (by decide)).data.toList.filter fun r =>
          isConsolidationEntry r &&
            (upgradeValidatorRegistrations s).any (·.validatorIndex == r.targetIndex)).map
        fun r => (r.validatorIndex, r.targetIndex) := by
  unfold getConsolidationTargets
  rw [← Array.foldl_toList]
  unfold OwnersDistinct at owners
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

/-- **Each applied transfer's source is active at the Heze epoch.**

The loop applies a pair only when its source is active in the state it reads.

A transfer keeps every other validator's activity, and never activates its own source.

So a validator active in the loop was active after the credential switch, which keeps activity.

It needs no premise on owners. -/
theorem appliedTransfers_active {pre : BeaconState preset .hegota}
    {t : ValidatorIndex × ValidatorIndex × Gwei} (member : t ∈ appliedTransfers pre) :
    activeAt pre t.1 = true := by
  unfold appliedTransfers at member
  split at member
  · rename_i creds thresholds credsOk
    rw [← activeAt_upgradeCredentials credsOk]
    split at member
    · rename_i st applied fold
      refine (foldlM_ok_invariant
        (fun st : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex × Gwei) =>
          (∀ i, activeAt st.1 i = true → activeAt creds i = true) ∧
            ∀ u ∈ st.2, activeAt creds u.1 = true)
        (fun st p st' ⟨kept, sources⟩ step => ?_) ⟨fun _ on => on, by simp⟩ fold).2 t member
      obtain ⟨b, acc⟩ := st
      obtain ⟨b', acc'⟩ := st'
      dsimp only at kept sources ⊢
      rcases applyCappedConsolidation_ok step with
        ⟨rfl, rfl⟩ | ⟨-, ⟨u, uOk, uOn⟩, -, tb, sb, -, -, -, moved, rfl⟩
      · exact ⟨kept, sources⟩
      have sourceOn : activeAt creds p.1 = true :=
        kept _ (by simp [activeAt, getValidator_eq_ok_iff.mp uOk, uOn])
      refine ⟨fun i on => ?_, fun v vIn => ?_⟩
      · by_cases same : i = p.1
        · rw [same]; exact sourceOn
        · exact kept i (by rwa [activeAt_applyUpgradeConsolidation moved same] at on)
      · rcases List.mem_append.mp vIn with old | new
        · exact sources v old
        · rw [List.mem_singleton.mp new]
          exact sourceOn
    · cases member
  · cases member

/-- **The upgrade applies the transfers of `cappedSelect`.**

It takes distinct owners and a successful `process_validator_pq_registrations`.

The pass applies the transfers that `cappedSelect` applies, in registration order.

The amounts agree too.

Its targets are those that recorded a threshold in the credential switch.

Its source and target are both active at the Heze epoch (fe6624861).

Its cap is `MAX_EFFECTIVE_BALANCE_PQ`, as `mergeCap` (b2ac52cef). -/
theorem appliedTransfers_eq_cappedSelect {pre merged creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (owners : OwnersDistinct pre (by decide))
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (appliedTransfers pre).map transferEvent =
      cappedSelect (balanceOf pre)
        (fun q => thresholds.contains q.2.toNat && activeAt pre q.1 && activeAt pre q.2)
        (mergeCap preset) [] (getConsolidationTargets pre) := by
  obtain ⟨out, ok⟩ := mergeConsolidationRegistrations_eq_ok.mp ok
  unfold processValidatorPqRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨⟨creds', thresholds'⟩, credsOk', ⟨first, applied⟩, fold, -⟩ := ok
  rw [credsOk] at credsOk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj credsOk')
  have named : appliedTransfers pre = applied := by
    simp only [appliedTransfers, credsOk, fold]
  obtain ⟨-, -, targets, -, balances, -⟩ := upgradeCredentials_frame credsOk
  rw [targets] at fold
  have start : balanceOf creds =
      (([] : List (ValidatorIndex × ValidatorIndex × Gwei)).map transferEvent).foldl transfer
        (balanceOf pre) := by
    funext i
    simp [balanceOf, balances]
  obtain ⟨eq, -⟩ := foldlM_applyCappedConsolidation_eq_cappedSelect
    (by simpa [transferPairs] using getConsolidationTargets_sources_nodup pre)
    (by simpa [transferPairs] using getConsolidationTargets_target_not_mem_sources owners) start
    (fun i _ => congrFun (activeAt_upgradeCredentials credsOk) i) fold
  rw [named, eq]
  rfl

/-- The pairs of the applied transfers, as natural events. -/
private theorem appliedConsolidations_eq_pairs (pre : BeaconState preset .hegota) :
    appliedConsolidations pre = ((appliedTransfers pre).map transferEvent).map Transfer.pair := by
  simp [appliedConsolidations, transferEvent, Transfer.pair, List.map_map, Function.comp_def]

/-- **Applied iff, at the upgrade, with the amount.**

It takes distinct owners and a successful pass.

An eligible pair (S, T) applies with amount `a` exactly when four things hold.

T keeps a self-registration and is compounding after the credential switch.

S and T are both active at the Heze epoch.

T's balance, with the amounts applied into it before, is below `MAX_EFFECTIVE_BALANCE_PQ`.

`a` is the fill: S's balance, or T's room below the cap if smaller. -/
theorem mem_appliedTransfers_iff {pre merged creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (owners : OwnersDistinct pre (by decide))
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    {before after : List (ValidatorIndex × ValidatorIndex)} {source target : ValidatorIndex}
    {a : Nat} (split : getConsolidationTargets pre = before ++ (source, target) :: after) :
    (source, target, a) ∈ (appliedTransfers pre).map transferEvent ↔
      ((∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = target.toNat) ∧
          ∃ v, creds.validators.data[target.toNat]? = some v ∧
            hasCompoundingWithdrawalCredential v = true) ∧
        activeAt pre source = true ∧ activeAt pre target = true ∧
        balanceOf pre target + inflowOf (cappedSelect (balanceOf pre)
            (fun q => thresholds.contains q.2.toNat && activeAt pre q.1 && activeAt pre q.2)
            (mergeCap preset) [] before) target < mergeCap preset ∧
        a = min (balanceOf pre source) (mergeCap preset - (balanceOf pre target +
          inflowOf (cappedSelect (balanceOf pre)
            (fun q => thresholds.contains q.2.toNat && activeAt pre q.1 && activeAt pre q.2)
            (mergeCap preset) [] before) target)) := by
  have sources := getConsolidationTargets_sources_nodup pre
  rw [split] at sources
  rw [appliedTransfers_eq_cappedSelect owners credsOk ok, split,
    mem_cappedSelect_iff (p := (source, target)) _ _ _ sources]
  simp only [Bool.and_eq_true, upgradeCredentials_contains_iff owners credsOk, and_assoc]

/-- **Applied iff, at the upgrade.**

The pair (S, T) applies exactly when `mem_appliedTransfers_iff` holds without its amount. -/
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
        balanceOf pre target + inflowOf (cappedSelect (balanceOf pre)
            (fun q => thresholds.contains q.2.toNat && activeAt pre q.1 && activeAt pre q.2)
            (mergeCap preset) [] before) target < mergeCap preset := by
  rw [appliedConsolidations_eq_pairs]
  constructor
  · intro member
    obtain ⟨⟨x, y, a⟩, inList, same⟩ := List.mem_map.mp member
    simp only [Transfer.pair, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨c1, c2, c3, c4, -⟩ := (mem_appliedTransfers_iff owners credsOk ok split).mp inList
    exact ⟨c1, c2, c3, c4⟩
  · rintro ⟨c1, c2, c3, c4⟩
    exact List.mem_map.mpr ⟨_, (mem_appliedTransfers_iff owners credsOk ok split).mpr
      ⟨c1, c2, c3, c4, rfl⟩, rfl⟩

/-- **Order corollary for the merge loop.** Take two successful folds from one state.

Their lists keep each target's own sources in the same order.

Then they apply the same transfers, amounts included, up to order, and leave the same balances. -/
theorem foldlM_applyCappedConsolidation_interleave {thresholds : Std.TreeMap Nat Gwei}
    {s first second : BeaconState preset .hegota} {l₁ l₂ : List (ValidatorIndex × ValidatorIndex)}
    {a₁ a₂ : List (ValidatorIndex × ValidatorIndex × Gwei)}
    (sources : (l₁.map Prod.fst).Nodup) (terminal : ∀ q ∈ l₁, q.2 ∉ l₁.map Prod.fst)
    (same : ∀ t, l₁.filter (fun q => decide (q.2 = t)) = l₂.filter fun q => decide (q.2 = t))
    (ok₁ : l₁.foldlM (applyCappedConsolidation thresholds) (s, []) = .ok (first, a₁))
    (ok₂ : l₂.foldlM (applyCappedConsolidation thresholds) (s, []) = .ok (second, a₂)) :
    (a₁.map transferEvent).Perm (a₂.map transferEvent) ∧ balanceOf first = balanceOf second := by
  -- Lists with the same pairs into each target are permutations of each other.
  have perm : l₁.Perm l₂ := by
    rw [List.perm_iff_count]
    intro p
    rw [← List.count_filter (p := fun q => decide (q.2 = p.2)) (by simp), same p.2,
      List.count_filter (by simp)]
  have sources₂ : (l₂.map Prod.fst).Nodup := (perm.map _).nodup_iff.mp sources
  have terminal₂ : ∀ q ∈ l₂, q.2 ∉ l₂.map Prod.fst := fun q member named =>
    terminal q (perm.mem_iff.mpr member) ((perm.map _).mem_iff.mpr named)
  have start : balanceOf s =
      (([] : List (ValidatorIndex × ValidatorIndex × Gwei)).map transferEvent).foldl transfer
        (balanceOf s) := rfl
  obtain ⟨eq₁, bal₁⟩ := foldlM_applyCappedConsolidation_eq_cappedSelect (b := balanceOf s)
    (active := activeAt s) (by simpa [transferPairs] using sources)
    (by simpa [transferPairs] using terminal) start (fun _ _ => rfl) ok₁
  obtain ⟨eq₂, bal₂⟩ := foldlM_applyCappedConsolidation_eq_cappedSelect (b := balanceOf s)
    (active := activeAt s) (by simpa [transferPairs] using sources₂)
    (by simpa [transferPairs] using terminal₂) start (fun _ _ => rfl) ok₂
  simp only [List.map_nil] at eq₁ eq₂
  have applied : (a₁.map transferEvent).Perm (a₂.map transferEvent) := by
    rw [eq₁, eq₂]
    exact cappedSelect_perm_of_filter _ _ _ same
  obtain ⟨new, sub, newEq⟩ := cappedSelect_eq_append (balanceOf s)
    (fun q => thresholds.contains q.2.toNat && activeAt s q.1 && activeAt s q.2)
    (mergeCap preset) [] l₁
  rw [← eq₁, List.nil_append] at newEq
  have firsts : (a₁.map transferEvent).map Prod.fst = (new.map Transfer.pair).map Prod.fst := by
    rw [newEq]; simp [Transfer.pair, Function.comp_def]
  refine ⟨applied, ?_⟩
  rw [bal₁, bal₂]
  refine transfer_perm (balanceOf s) applied ?_ ?_
  · rw [firsts]; exact (sub.map _).nodup sources
  · intro e member named
    rw [newEq] at member
    rw [firsts] at named
    exact terminal _ (sub.subset (List.mem_map_of_mem (f := Transfer.pair) member))
      ((sub.map _).subset named)

/-- Each transfer of the loop moves at most its source's balance, as the fill takes a minimum. -/
theorem cappedSelect_amount_le (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (cap : Nat) :
    ∀ (acc : List Transfer) (l : List (ValidatorIndex × ValidatorIndex)),
      (∀ e ∈ acc, e.2.2 ≤ b e.1) → ∀ e ∈ cappedSelect b eligible cap acc l, e.2.2 ≤ b e.1
  | acc, [], within => by simpa [cappedSelect] using within
  | acc, p :: l, within => by
    unfold cappedSelect
    split
    · refine cappedSelect_amount_le b eligible cap _ l fun e member => ?_
      rcases List.mem_append.mp member with old | new
      · exact within e old
      · rw [List.mem_singleton.mp new]
        exact Nat.min_le_left _ _
    · exact cappedSelect_amount_le b eligible cap acc l within

/-- **The registration pass keeps the balance sum** over indices that hold every transfer's ends.

The owners are distinct, so the sources are distinct and no target is a source.

Each amount is at most its source's Heze balance, by the fill.

So each transfer moves what its source held, and the sum over `xs` stays. -/
theorem upgradeTransfers_conserved {pre merged : BeaconState preset .hegota}
    (owners : OwnersDistinct pre (by decide))
    (ok : mergeConsolidationRegistrations pre = .ok merged) (xs : List ValidatorIndex)
    (unique : xs.Nodup)
    (inside : ∀ e ∈ (appliedTransfers pre).map transferEvent, e.1 ∈ xs ∧ e.2.1 ∈ xs) :
    (xs.map (balanceOf merged)).sum = (xs.map (balanceOf pre)).sum := by
  obtain ⟨creds, thresholds, -, credsOk, -⟩ := mergeConsolidationRegistrations_ok ok
  obtain ⟨sources, terminal⟩ := appliedTransfers_sources_terminal owners
  have eq := appliedTransfers_eq_cappedSelect owners credsOk ok
  have fits : ∀ e ∈ (appliedTransfers pre).map transferEvent, e.2.2 ≤ balanceOf pre e.1 :=
    fun e member => cappedSelect_amount_le _ _ _ [] _ (by simp) e (eq ▸ member)
  rw [balanceOf_mergeConsolidationRegistrations ok]
  exact transfer_conserved xs unique _ sources terminal inside fits

/-! ## The order witness -/

/-- The starting balances of the witness, in Gwei.

Target 1 holds 8,191 ETH, and sources 2 and 3 hold 2 ETH and 1 ETH. -/
def witnessBalance (i : ValidatorIndex) : Nat :=
  if i = 1 then 8191 * 10 ^ 9 else if i = 2 then 2 * 10 ^ 9 else if i = 3 then 10 ^ 9 else 0

/-- The cap of the merge loop is 8,192 ETH on both presets. -/
theorem mergeCap_presets :
    mergeCap Preset.mainnet = 8192 * 10 ^ 9 ∧ mergeCap Preset.minimal = 8192 * 10 ^ 9 := by
  decide

/-- **The applied transfers depend on the order.** The first source fills the target.

In one order source 2 moves 1 ETH and keeps 1 ETH, and source 3 is skipped at the cap.

In the other, source 3 moves its 1 ETH and source 2 is skipped, keeping its 2 ETH.

The target ends at 8,192 ETH either way, but the sources' balances differ. -/
theorem cappedSelect_order_witness :
    cappedSelect witnessBalance (fun _ => true) (8192 * 10 ^ 9) [] [(2, 1), (3, 1)] =
        [(2, 1, 10 ^ 9)] ∧
      cappedSelect witnessBalance (fun _ => true) (8192 * 10 ^ 9) [] [(3, 1), (2, 1)] =
        [(3, 1, 10 ^ 9)] ∧
      [((2 : ValidatorIndex), (1 : ValidatorIndex), 10 ^ 9)].foldl transfer witnessBalance 2 =
        10 ^ 9 ∧
      [((3 : ValidatorIndex), (1 : ValidatorIndex), 10 ^ 9)].foldl transfer witnessBalance 2 =
        2 * 10 ^ 9 := by
  decide

end EthLib.Consensus.MassConsolidation
