module

public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits
import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.AttesterRecords
public import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.EpochUpdates

/-!
# Proofs: the reserve that leaves the curve over a run

From PQ the reserve rewards pay the reserve of the previous epoch at the rate of the curve.

`reserveIssuanceAt_le_wave` splits the issuance of an epoch into a steady bound and a wave.

The wave is the reserve that leaves the curve, at the largest rate.

This module bounds that wave over a run by the churn of its two queues.

A validator leaves the curve at its exit epoch, which one of the two queues sets.

The upgrade to PQ sets the exit epoch of the validators it exits, once.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-! ## Churn envelopes -/

/-- A bound on the exit churn of an epoch whose active stake is at most the budget, at every fork.

Before Gloas the churn is at most `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.

From Gloas it is the larger of `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA` and the share of the stake. -/
def exitChurnEnvelope (config : Config) (budget : Nat) : Nat :=
  max config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
    (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (budget / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat))

/-- A bound on the consolidation churn of an epoch whose active stake is at most the budget.

Before Gloas the churn is at most the balance churn.

From Gloas it is the share of the stake under `CONSOLIDATION_CHURN_LIMIT_QUOTIENT`. -/
def consolidationChurnEnvelope (config : Config) (budget : Nat) : Nat :=
  max
    (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (budget / config.CHURN_LIMIT_QUOTIENT.toNat))
    (budget / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat)

/-! ## The stake that lands in a window of exit epochs -/

/-- The effective balances of the activated validators whose exit epoch is in a window.

The window is the epochs from `low` to `high`, both included. -/
def windowStake (state : BeaconState preset fork) (low high : Nat) : Nat :=
  ((state.validators.data.toList.filter fun v =>
    v.activationEpoch != FAR_FUTURE_EPOCH && decide (low ≤ v.exitEpoch.toNat) &&
      decide (v.exitEpoch.toNat ≤ high)).map (·.effectiveBalance.toNat)).sum

/-- The reserve that leaves the curve at the current epoch lands at that epoch.

A validator of the reserve at the previous epoch is active there.

So it has an activation epoch, and its exit is later.

It is not active now, so its exit epoch is at most the current epoch. -/
theorem reserveDepartingSum_le_windowStake (next : (getPreviousEpoch state).toNat + 1 =
    (getCurrentEpoch state).toNat) :
    reserveDepartingSum state ≤
      windowStake state (getCurrentEpoch state).toNat (getCurrentEpoch state).toNat := by
  unfold reserveDepartingSum windowStake
  have mapped : ∀ l : List (Validator × Nat),
      ((l.filter fun entry => reserveEntry state (getPreviousEpoch state) entry &&
        !isActiveValidator entry.1 (getCurrentEpoch state)).map
          (·.1.effectiveBalance.toNat)).sum ≤
        (((l.map (·.1)).filter fun v =>
          v.activationEpoch != FAR_FUTURE_EPOCH &&
            decide ((getCurrentEpoch state).toNat ≤ v.exitEpoch.toNat) &&
            decide (v.exitEpoch.toNat ≤ (getCurrentEpoch state).toNat)).map
              (·.effectiveBalance.toNat)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons entry rest ih =>
      simp only [List.filter_cons, List.map_cons]
      split
      · rename_i leaving
        simp only [reserveEntry, Bool.and_eq_true, Bool.not_eq_true'] at leaving
        obtain ⟨⟨before, -⟩, now⟩ := leaving
        have assigned := Internal.assigned_of_active before
        have reached := activationLe_of_active before
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
          Bool.and_eq_false_iff, decide_eq_false_iff_not] at before now
        have bound := entry.1.activationEpoch.toNat_lt
        have kept : (entry.1.activationEpoch != FAR_FUTURE_EPOCH &&
            decide ((getCurrentEpoch state).toNat ≤ entry.1.exitEpoch.toNat) &&
            decide (entry.1.exitEpoch.toNat ≤ (getCurrentEpoch state).toNat)) = true := by
          simp only [bne_iff_ne, ne_eq, assigned, not_false_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, true_and]
          have exitAfter := UInt64.lt_iff_toNat_lt.mp before.2
          have activationBefore := UInt64.le_iff_toNat_le.mp before.1
          rcases now with late | gone
          · exfalso
            exact late (UInt64.le_iff_toNat_le.mpr (by
              have := UInt64.le_iff_toNat_le.mp reached
              omega))
          · have exitBy := UInt64.not_lt.mp gone
            have := UInt64.le_iff_toNat_le.mp exitBy
            omega
        simp only [kept, ↓reduceIte]
        exact Nat.add_le_add_left ih _
      · split
        · exact Nat.le_trans ih (Nat.le_add_left _ _)
        · exact ih
  simpa [List.zipIdx_map_fst] using mapped state.validators.data.toList.zipIdx

/-! ## The room a queue leaves in a window

A queue whose earliest open epoch `E` is in a window can still land the churn `a` left at `E`.

It can land one churn at each later epoch of the window.

A queue whose earliest open epoch is before the window opens a fresh churn at each of its epochs.

One churn more covers a queue past the window. -/

/-- The stake a queue can still land in the window from `low` to `high`, at a churn per epoch. -/
def queueRoom (earliest left churn low high : Nat) : Nat :=
  if earliest < low then (high + 1 - low) * churn + churn
  else if earliest ≤ high then left + (high - earliest) * churn + churn
  else churn

/-- The room of a queue is at most one churn for each epoch of the window, plus one and its rest.
-/
theorem queueRoom_le (earliest left churn low high : Nat) :
    queueRoom earliest left churn low high ≤ (high + 1 - low) * churn + churn + left := by
  unfold queueRoom
  split
  · omega
  · split
    · rename_i before within
      have : (high - earliest) * churn ≤ (high + 1 - low) * churn :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · omega

/-- A window that starts later leaves a queue no more room. -/
theorem queueRoom_anti {earliest left churn low low' high : Nat} (later : low ≤ low') :
    queueRoom earliest left churn low' high ≤ queueRoom earliest left churn low high := by
  unfold queueRoom
  by_cases early' : earliest < low'
  · by_cases early : earliest < low
    · simp only [early', early, ↓reduceIte]
      have : (high + 1 - low') * churn ≤ (high + 1 - low) * churn :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [early', early, ↓reduceIte]
      split
      · have : (high + 1 - low') * churn ≤ (high - earliest) * churn :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have : (high + 1 - low') * churn = 0 := by
          rw [show high + 1 - low' = 0 by omega, Nat.zero_mul]
        omega
  · have early : ¬ earliest < low := by omega
    simp only [early', early, ↓reduceIte]
    exact Nat.le_refl _

/-- A booking spends the room of its queue by at least the stake it lands in the window.

The booking opens no earlier than a first epoch inside the window.

It reads a churn `c` at most the envelope, and lands its amount at `earliest'`.

It spends the churn `avail` at its first open epoch `base`, and `c` for each epoch it adds.

`churnQueue_spend` states that spending. -/
theorem queueRoom_spend
    {earliest left c churn low high first base avail earliest' left' amount : Nat}
    (opened : low ≤ first) (bounded : c ≤ churn)
    (baseEq : base = max earliest first)
    (availEq : avail = if earliest < base then c else left)
    (after : base ≤ earliest')
    (spend : left' + amount = avail + (earliest' - base) * c) :
    (if earliest' ≤ high then amount else 0) + queueRoom earliest' left' churn low high ≤
      queueRoom earliest left churn low high := by
  have notEarly' : ¬ earliest' < low := by omega
  unfold queueRoom
  simp only [notEarly', ↓reduceIte]
  by_cases lands : earliest' ≤ high
  · simp only [lands, ↓reduceIte]
    -- The added epochs cost at most one envelope each.
    have perEpoch : (earliest' - base) * c ≤ (earliest' - base) * churn :=
      Nat.mul_le_mul_left _ bounded
    have split : (earliest' - base) * churn + (high - earliest') * churn =
        (high - base) * churn := by
      rw [← Nat.add_mul, show earliest' - base + (high - earliest') = high - base by omega]
    by_cases reset : earliest < base
    · simp only [reset, ↓reduceIte] at availEq
      subst availEq
      by_cases early : earliest < low
      · simp only [early, ↓reduceIte]
        have room : (high - base) * churn + churn ≤ (high + 1 - low) * churn := by
          rw [show high + 1 - low = high - base + 1 + (base - low) by omega, Nat.add_mul,
            Nat.add_mul, Nat.one_mul]
          omega
        omega
      · have within : earliest ≤ high := by omega
        simp only [early, within, ↓reduceIte]
        have room : (high - base) * churn + churn ≤ (high - earliest) * churn := by
          rw [show high - earliest = high - base + 1 + (base - earliest - 1) by omega, Nat.add_mul,
            Nat.add_mul, Nat.one_mul]
          omega
        omega
    · simp only [reset, ↓reduceIte] at availEq
      subst availEq
      have same : base = earliest := by omega
      subst same
      have early : ¬ base < low := by omega
      have within : base ≤ high := by omega
      simp only [early, within, ↓reduceIte]
      omega
  · simp only [lands, ↓reduceIte]
    split
    · omega
    · split <;> omega

/-- The lift a pending consolidation from a source can still apply.

It is the larger of the balance of the source and its effective balance.

The pass moves at most the smaller of the two to the target.

The larger stays when the source rises by hysteresis, which the window counts too. -/
def sourceLift (state : BeaconState preset fork) (position : Nat) : Nat :=
  max (((state.validators.data[position]?).map (·.effectiveBalance.toNat)).getD 0)
    (((state.balances.data[position]?).map (·.toNat)).getD 0)

/-- The lifts the pending consolidations can still apply, by their sources.

From PQ the frozen raise lifts a target without a seat by its source. -/
def pendingLifts (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then
    ((state.pendingConsolidations electra).data.toList.map fun pending =>
      sourceLift state pending.sourceIndex.toNat).sum
  else 0

/-- The lift by hysteresis the validator at a position can still apply to a window.

The window runs from the current epoch through `high`.

It is the balance above the effective balance of an activated validator with its exit there.

A validator outside the window lands nothing in it, whatever its effective balance. -/
def excessAt (state : BeaconState preset fork) (high position : Nat) : Nat :=
  match state.validators.data[position]?, state.balances.data[position]? with
  | some v, some b =>
    if v.activationEpoch != FAR_FUTURE_EPOCH &&
        decide ((getCurrentEpoch state).toNat ≤ v.exitEpoch.toNat) &&
        decide (v.exitEpoch.toNat ≤ high) then
      b.toNat - v.effectiveBalance.toNat
    else 0
  | _, _ => 0

/-- The lifts a state can still apply to the stake with an exit.

A pending consolidation can raise its target by its source.

A validator with an exit in the window can rise by hysteresis up to its balance. -/
def liftsLeft (state : BeaconState preset fork) (high : Nat) : Nat :=
  pendingLifts state + ((List.range state.validators.data.size).map (excessAt state high)).sum

/-- The potential of a state for the window through `high`.

It is the room of its two queues at the churn envelopes of a budget, and its lifts.

Before Electra there are no queues. -/
def chargePotential (config : Config) (budget high : Nat) (state : BeaconState preset fork) :
    Nat :=
  (if electra : .pectra ≤ fork then
    queueRoom (state.earliestExitEpoch electra).toNat (state.exitBalanceToConsume electra).toNat
        (exitChurnEnvelope config budget) ((getCurrentEpoch state).toNat + 1) high +
      queueRoom (state.earliestConsolidationEpoch electra).toNat
        (state.consolidationBalanceToConsume electra).toNat
        (consolidationChurnEnvelope config budget) ((getCurrentEpoch state).toNat + 1) high
  else 0) + liftsLeft state high

/-- One step of a run charges the reserve that leaves the curve to the potential.

The stake that lands from the current epoch through `high` and the potential decrease together.

What leaves at the step is at most that decrease, plus the credits of the step.

The step's credits are what it adds to the balances of validators with an exit and to the upgrade.
-/
def ChargeStep (config : Config) (budget high : Nat) {f h : Base.Fork}
    (s : BeaconState preset f) (t : BeaconState preset h) (departed credits : Nat) : Prop :=
  windowStake t (getCurrentEpoch t).toNat high + departed + chargePotential config budget high t ≤
    windowStake s (getCurrentEpoch s).toNat high + chargePotential config budget high s + credits

/-- Writing one entry that a filter drops adds at most the new entry to the filtered sum. -/
private theorem sum_filter_set_le {α : Type} (f : α → Nat) (p : α → Bool) (w : α) :
    ∀ (l : List α) (i : Nat), (∀ a ∈ l[i]?, p a = false) →
      (((l.set i w).filter p).map f).sum ≤ ((l.filter p).map f).sum + (if p w then f w else 0)
  | [], _, _ => by simp
  | a :: rest, 0, dropped => by
    have old : p a = false := dropped a (by simp)
    by_cases new : p w = true
    · simp [old, new]
      omega
    · simp [old, new]
  | a :: rest, i + 1, dropped => by
    have ih := sum_filter_set_le f p w rest i (fun b member => dropped b (by simpa using member))
    by_cases kept : p a = true <;> simp [kept] <;> omega

/-- Writing one entry of a list swaps its term in a filtered sum for the term of the new entry. -/
private theorem sum_filter_set_eq {α : Type} (f : α → Nat) (p : α → Bool) (w : α) :
    ∀ (l : List α) (i : Nat) (old : α), l[i]? = some old →
      (((l.set i w).filter p).map f).sum + (if p old then f old else 0) =
        ((l.filter p).map f).sum + (if p w then f w else 0)
  | [], _, _, found => by simp at found
  | a :: rest, 0, old, found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    by_cases new : p w = true <;> by_cases was : p a = true <;> simp [new, was] <;> omega
  | a :: rest, i + 1, old, found => by
    have ih := sum_filter_set_eq f p w rest i old (by simpa using found)
    by_cases kept : p a = true <;> simp [kept] <;> omega

/-- A sum over positions that changes only at one position inside it swaps its term there. -/
private theorem sum_range_change (g h : Nat → Nat) (i : Nat) (others : ∀ j, j ≠ i → g j = h j) :
    ∀ n, i < n → ((List.range n).map g).sum + h i = ((List.range n).map h).sum + g i
  | 0, inside => absurd inside (Nat.not_lt_zero _)
  | n + 1, inside => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases here : n = i
    · subst here
      have same : ((List.range n).map g).sum = ((List.range n).map h).sum :=
        congrArg List.sum (List.map_congr_left fun j member =>
          others j (Nat.ne_of_lt (List.mem_range.mp member)))
      omega
    · have ih := sum_range_change g h i others n (by omega)
      have step := others n here
      omega

/-- A sum over positions that grows only at one position grows by at most its new value there. -/
private theorem sum_range_le_of_ne (g h : Nat → Nat) (i : Nat) (others : ∀ j, j ≠ i → g j ≤ h j) :
    ∀ n, ((List.range n).map g).sum ≤ ((List.range n).map h).sum + (if i < n then g i else 0)
  | 0 => by simp
  | n + 1 => by
    have ih := sum_range_le_of_ne g h i others n
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases here : n = i
    · subst here
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at ih
      simp only [Nat.lt_succ_self, ↓reduceIte]
      omega
    · have step := others n here
      by_cases inside : i < n
      · simp only [inside, ↓reduceIte] at ih
        simp only [Nat.lt_succ_of_lt inside, ↓reduceIte]
        omega
      · have notInside : ¬ i < n + 1 := by omega
        simp only [inside, ↓reduceIte, Nat.add_zero] at ih
        simp only [notInside, ↓reduceIte, Nat.add_zero]
        omega

/-- A filter whose test is the disjoint union of two others sums to their two sums. -/
private theorem sum_filter_split {α : Type} (f : α → Nat) (p q r : α → Bool)
    (union : ∀ a, p a = (q a || r a)) (apart : ∀ a, ¬ (q a = true ∧ r a = true)) :
    ∀ l : List α, ((l.filter p).map f).sum =
      ((l.filter q).map f).sum + ((l.filter r).map f).sum
  | [] => by simp
  | a :: rest => by
    have ih := sum_filter_split f p q r union apart rest
    have no := apart a
    cases hq : q a <;> cases hr : r a <;> simp_all <;> omega

/-- A step that keeps everything a charge reads, and the current epoch, is a charge step.

It has no departure and no credit. -/
theorem ChargeStep.of_same {config : Config} {budget high : Nat} {s t : BeaconState preset fork}
    (validators : t.validators = s.validators) (balances : t.balances = s.balances)
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (queues : ∀ electra : .pectra ≤ fork,
      t.pendingConsolidations electra = s.pendingConsolidations electra ∧
        t.earliestExitEpoch electra = s.earliestExitEpoch electra ∧
        t.exitBalanceToConsume electra = s.exitBalanceToConsume electra ∧
        t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra ∧
        t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra) :
    ChargeStep config budget high s t 0 0 := by
  unfold ChargeStep chargePotential liftsLeft pendingLifts sourceLift excessAt windowStake
  by_cases electra : Fork.pectra ≤ fork
  · obtain ⟨pending, earliest, left, earliestC, leftC⟩ := queues electra
    simp only [electra, ↓reduceDIte, validators, balances, epoch, pending, earliest, left,
      earliestC, leftC, Nat.add_zero, Nat.le_refl]
  · simp only [electra, ↓reduceDIte, validators, balances, epoch, Nat.add_zero, Nat.le_refl]

/-- A sum over positions is at most another when it is at each position. -/
private theorem sum_range_le (g h : Nat → Nat) (le : ∀ j, g j ≤ h j) :
    ∀ n, ((List.range n).map g).sum ≤ ((List.range n).map h).sum
  | 0 => by simp
  | n + 1 => by
    have ih := sum_range_le g h le n
    have here := le n
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

/-- A sum of a list is at most another when each term is. -/
private theorem sum_map_le {α : Type} (f g : α → Nat) (le : ∀ a, f a ≤ g a) :
    ∀ l : List α, (l.map f).sum ≤ (l.map g).sum
  | [] => by simp
  | a :: rest => by
    have ih := sum_map_le f g le rest
    have here := le a
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A step that keeps what a charge reads of the records, the queues and the epoch is a charge step.

It reads the activation epoch, the exit epoch and the effective balance of each validator.

It has no departure and no credit when no excess grows. -/
theorem ChargeStep.of_keys {config : Config} {budget high : Nat} {s t : BeaconState preset fork}
    (keys : ∀ j : Nat,
      (t.validators.data[j]?).map (fun v : Validator =>
          (v.activationEpoch, v.exitEpoch, v.effectiveBalance)) =
        (s.validators.data[j]?).map (fun v : Validator =>
          (v.activationEpoch, v.exitEpoch, v.effectiveBalance)))
    (excess : ∀ j, excessAt t high j ≤ excessAt s high j)
    (balances : ∀ j : Nat, ((t.balances.data[j]?).map (fun x : Gwei => x.toNat)).getD 0 ≤
      ((s.balances.data[j]?).map (fun x : Gwei => x.toNat)).getD 0)
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (queues : ∀ electra : .pectra ≤ fork,
      t.pendingConsolidations electra = s.pendingConsolidations electra ∧
        t.earliestExitEpoch electra = s.earliestExitEpoch electra ∧
        t.exitBalanceToConsume electra = s.exitBalanceToConsume electra ∧
        t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra ∧
        t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra) :
    ChargeStep config budget high s t 0 0 := by
  let key := fun v : Validator => (v.activationEpoch, v.exitEpoch, v.effectiveBalance)
  have listed : t.validators.data.toList.map key = s.validators.data.toList.map key :=
    List.ext_getElem? fun j => by simpa only [List.getElem?_map, Array.getElem?_toList] using keys j
  have sizes : t.validators.data.size = s.validators.data.size := by
    simpa using congrArg List.length listed
  -- The window reads only the keys.
  have window : ∀ (state : BeaconState preset fork) (low : Nat), windowStake state low high =
      (((state.validators.data.toList.map key).filter fun k =>
        k.1 != FAR_FUTURE_EPOCH && decide (low ≤ k.2.1.toNat) &&
          decide (k.2.1.toNat ≤ high)).map (·.2.2.toNat)).sum := by
    intro state low
    unfold windowStake
    rw [List.filter_map, List.map_map]
    rfl
  have stake : windowStake t (getCurrentEpoch s).toNat high =
      windowStake s (getCurrentEpoch s).toNat high := by
    rw [window, window, listed]
  -- The pending lifts read only the effective balances.
  have effective : ∀ j : Nat,
      (t.validators.data[j]?).map (fun x : Validator => x.effectiveBalance.toNat) =
      (s.validators.data[j]?).map (fun x : Validator => x.effectiveBalance.toNat) := by
    intro j
    have := congrArg (Option.map fun k : Epoch × Epoch × Gwei => k.2.2.toNat) (keys j)
    rw [Option.map_map, Option.map_map] at this
    exact this
  have excesses := sum_range_le _ _ excess s.validators.data.size
  -- No balance rises, so no source lifts more.
  have sources : ∀ j, sourceLift t j ≤ sourceLift s j := by
    intro j
    unfold sourceLift
    rw [effective j]
    have := balances j
    omega
  unfold ChargeStep chargePotential liftsLeft pendingLifts
  by_cases electra : Fork.pectra ≤ fork
  · obtain ⟨pending, earliest, left, earliestC, leftC⟩ := queues electra
    have lifted := sum_map_le (fun p : PendingConsolidation => sourceLift t p.sourceIndex.toNat)
      (fun p => sourceLift s p.sourceIndex.toNat) (fun p => sources _)
      (s.pendingConsolidations electra).data.toList
    simp only [electra, ↓reduceDIte, pending, earliest, left, earliestC, leftC, epoch,
      sizes, stake]
    omega
  · simp only [electra, ↓reduceDIte, sizes, epoch, stake]
    omega

/-- A step that keeps everything a charge reads but moves the epoch on by one is a charge step.

What lands at the epoch it leaves departs, and the window of the queues starts one epoch later. -/
theorem ChargeStep.of_next_epoch {config : Config} {budget high : Nat}
    {s t : BeaconState preset fork}
    (validators : t.validators = s.validators) (balances : t.balances = s.balances)
    (next : (getCurrentEpoch t).toNat = (getCurrentEpoch s).toNat + 1)
    (ahead : (getCurrentEpoch s).toNat ≤ high)
    (queues : ∀ electra : .pectra ≤ fork,
      t.pendingConsolidations electra = s.pendingConsolidations electra ∧
        t.earliestExitEpoch electra = s.earliestExitEpoch electra ∧
        t.exitBalanceToConsume electra = s.exitBalanceToConsume electra ∧
        t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra ∧
        t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra) :
    ChargeStep config budget high s t
      (windowStake s (getCurrentEpoch s).toNat (getCurrentEpoch s).toNat) 0 := by
  have split : windowStake s (getCurrentEpoch s).toNat high =
      windowStake s (getCurrentEpoch s).toNat (getCurrentEpoch s).toNat +
        windowStake s ((getCurrentEpoch s).toNat + 1) high := by
    unfold windowStake
    refine sum_filter_split _ _ _ _ (fun v => ?_) (fun v => ?_) _
    · by_cases assigned : (v.activationEpoch != FAR_FUTURE_EPOCH) = true
      · simp only [assigned, Bool.true_and]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · simp_all
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  have landed : windowStake t (getCurrentEpoch t).toNat high =
      windowStake s ((getCurrentEpoch s).toNat + 1) high := by
    rw [next]
    unfold windowStake
    rw [validators]
  unfold ChargeStep
  rw [landed, split]
  -- The window of the excesses starts one epoch later, so it drops the exits at the epoch left.
  have later : ∀ j, excessAt t high j ≤ excessAt s high j := by
    intro j
    unfold excessAt
    rw [validators, balances, next]
    split
    · split
      · rename_i kept
        simp only [Bool.and_eq_true, decide_eq_true_eq] at kept
        split
        · exact Nat.le_refl _
        · rename_i dropped
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at dropped
          exact absurd kept.2 (dropped ⟨kept.1.1, by omega⟩)
      · exact Nat.zero_le _
    · exact Nat.le_refl _
  have excesses := sum_range_le _ _ later s.validators.data.size
  have room : chargePotential config budget high t ≤ chargePotential config budget high s := by
    unfold chargePotential liftsLeft pendingLifts sourceLift
    by_cases electra : Fork.pectra ≤ fork
    · obtain ⟨pending, earliest, left, earliestC, leftC⟩ := queues electra
      simp only [electra, ↓reduceDIte, validators, balances, pending, earliest, left, earliestC,
        leftC, next]
      have exit := queueRoom_anti (earliest := (s.earliestExitEpoch electra).toNat)
        (left := (s.exitBalanceToConsume electra).toNat) (churn := exitChurnEnvelope config budget)
        (high := high) (show (getCurrentEpoch s).toNat + 1 ≤ (getCurrentEpoch s).toNat + 1 + 1 by
          omega)
      have consolidation := queueRoom_anti
        (earliest := (s.earliestConsolidationEpoch electra).toNat)
        (left := (s.consolidationBalanceToConsume electra).toNat)
        (churn := consolidationChurnEnvelope config budget) (high := high)
        (show (getCurrentEpoch s).toNat + 1 ≤ (getCurrentEpoch s).toNat + 1 + 1 by omega)
      omega
    · simp only [electra, ↓reduceDIte, validators, Nat.zero_add]
      omega
  omega

/-- A placement by a churn queue spends the room of the queue by what it lands in the window.

The queue must open no earlier than the window, with a churn within the envelope. -/
private theorem queueRoom_churnQueue {earliest first c left amount epoch left' : UInt64}
    {churn low high : Nat}
    (placed : churnQueue earliest first c left amount = .ok (epoch, left'))
    (opened : low ≤ first.toNat) (bounded : c.toNat ≤ churn) :
    (if epoch.toNat ≤ high then amount.toNat else 0) +
        queueRoom epoch.toNat left'.toNat churn low high ≤
      queueRoom earliest.toNat left.toNat churn low high := by
  obtain ⟨after, spent, -⟩ := churnQueue_spend placed
  refine queueRoom_spend (first := first.toNat) (base := (max earliest first).toNat)
    (avail := (if earliest < max earliest first then c else left).toNat) opened bounded
    ?_ ?_ (UInt64.le_iff_toNat_le.mp after) spent
  · rw [UInt64.max_def, Nat.max_def]
    split
    · rename_i le
      rw [ite_eq_left (UInt64.le_iff_toNat_le.mp le)]
    · rename_i gt
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp gt)
      rw [ite_eq_right (by omega)]
  · by_cases lt : earliest < max earliest first
    · simp only [lt, ↓reduceIte]
      rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mp lt)]
    · simp only [lt, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun h => absurd (UInt64.lt_iff_toNat_lt.mpr h) lt)]

/-- The balance of the validator at a position above its effective balance. -/
def bookingExcess (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]?, state.balances.data[position]? with
  | some v, some b => b.toNat - v.effectiveBalance.toNat
  | _, _ => 0

/-- Writing exit and withdrawable epochs to a validator with no exit moves its stake and excess.

Its effective balance lands in the window only if its new exit epoch does.

Every effective balance stays.

The excesses grow at most by its balance above its effective balance. -/
private theorem exitWritten {s t : BeaconState preset fork} {index : Nat} {v : Validator}
    {exit withdrawable : Epoch} {high : Nat} {inside : index < s.validators.data.size}
    (below : high < 2 ^ 64 - 1) (read : s.validators.data[index]? = some v)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH)
    (validatorsT : t.validators.data = (s.validators.set index
      { v with exitEpoch := exit, withdrawableEpoch := withdrawable } inside).data)
    (balancesT : t.balances = s.balances) (epochT : getCurrentEpoch t = getCurrentEpoch s) :
    windowStake t (getCurrentEpoch t).toNat high ≤
        windowStake s (getCurrentEpoch s).toNat high +
          (if exit.toNat ≤ high then v.effectiveBalance.toNat else 0) ∧
      (∀ j : Nat,
        (t.validators.data[j]?).map (fun x : Validator => x.effectiveBalance.toNat) =
          (s.validators.data[j]?).map (fun x : Validator => x.effectiveBalance.toNat)) ∧
      t.validators.data.size = s.validators.data.size ∧
      ((List.range s.validators.data.size).map (excessAt t high)).sum ≤
        ((List.range s.validators.data.size).map (excessAt s high)).sum +
          bookingExcess s index := by
  -- The written validator keeps all but its exit and withdrawable epochs.
  have readNew : ∀ j, (((s.validators.set index
      { v with exitEpoch := exit, withdrawableEpoch := withdrawable } inside).data)[j]?) =
      if index = j then
        some { v with exitEpoch := exit, withdrawableEpoch := withdrawable }
      else s.validators.data[j]? := by
    intro j
    simp only [Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set]
  have sizeT : t.validators.data.size = s.validators.data.size := by
    rw [validatorsT]
    simp
  -- The effective balance of the validator lands only if its exit is in the window.
  have landed : windowStake t (getCurrentEpoch t).toNat high ≤
      windowStake s (getCurrentEpoch s).toNat high +
        (if exit.toNat ≤ high then v.effectiveBalance.toNat else 0) := by
    unfold windowStake
    rw [validatorsT, epochT, Serialization.Ssz.RootedForkList.data_set, Array.toList_set]
    refine (sum_filter_set_le _ _ _ _ index (fun a member => ?_)).trans
      (Nat.add_le_add_left ?_ _)
    · have atIndex : s.validators.data.toList[index]? = some v := by
        simpa using read
      rw [atIndex, Option.mem_some_iff] at member
      subst member
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      simp only [far, farNat, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
      exact .inr below
    · split
      · rename_i kept
        simp only [Bool.and_eq_true, decide_eq_true_eq] at kept
        simp only [kept.2, ↓reduceIte, Nat.le_refl]
      · exact Nat.zero_le _
  -- The write keeps every effective balance.
  have effective : ∀ j : Nat,
      (t.validators.data[j]?).map (fun x : Validator => x.effectiveBalance.toNat) =
      (s.validators.data[j]?).map (fun x : Validator => x.effectiveBalance.toNat) := by
    intro j
    rw [validatorsT, readNew]
    split
    · rename_i same
      subst same
      simp [read]
    · rfl
  -- The write adds the excess of the validator, and keeps every other.
  have others : ∀ j, j ≠ index → excessAt t high j ≤ excessAt s high j := by
    intro j other
    unfold excessAt
    rw [validatorsT, readNew, balancesT, ite_eq_right (Ne.symm other), epochT]
  have mine : excessAt t high index ≤ bookingExcess s index := by
    unfold excessAt bookingExcess
    rw [validatorsT, readNew, balancesT, ite_eq_left rfl, read]
    cases s.balances.data[index]? with
    | none => exact Nat.le_refl _
    | some b =>
      dsimp only
      split <;> omega
  have excess := sum_range_le_of_ne (excessAt t high) (excessAt s high) index others
    s.validators.data.size
  refine ⟨landed, effective, sizeT, ?_⟩
  split at excess <;> omega

/-- From Electra, the start of an exit is a charge step, with no departure.

The exit queue lands the effective balance of the validator in the window only if its room allows.

The step credits the balance of the validator above its effective balance, which can now lift it.

The window must end before `FAR_FUTURE_EPOCH`, and the exit churn must be within its envelope. -/
theorem ChargeStep.initiateValidatorExit {config : Config} {budget high : Nat}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (below : high < 2 ^ 64 - 1)
    (envelope : ∀ churn, exitChurnLimit config s = .ok churn →
      churn.toNat ≤ exitChurnEnvelope config budget)
    (ok : Consensus.initiateValidatorExit config s index = .ok t) :
    ChargeStep config budget high s t 0 (bookingExcess s index.toNat) := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · unfold ChargeStep
    omega
  have read := getValidator_eq_ok_iff.mp found
  simp only [exitQueue, electra, ↓reduceDIte] at queue
  obtain ⟨run, same⟩ := computeExitEpochAndUpdateChurn_steps queue
  simp only [ExitChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨inside, tEq⟩ := setValidator_ok set
  -- The exit queue spends its room by at least what the exit lands in the window.
  have first := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  dsimp only [removeValidatorPqRegistration] at first
  have room := queueRoom_churnQueue (churn := exitChurnEnvelope config budget) (high := high)
    (low := (getCurrentEpoch s).toNat + 1)
    run.placed (by simp only [getCurrentEpoch] at first ⊢; omega) (envelope _ run.perEpochChurnOk)
  dsimp only [removeValidatorPqRegistration] at room
  have validatorsT : t.validators.data = (s.validators.set index.toNat
      { v with exitEpoch := run.epoch, withdrawableEpoch := withdrawable } inside).data := by
    rw [tEq]
    rfl
  have balancesT : t.balances = s.balances := by rw [tEq]; rfl
  have epochT : getCurrentEpoch t = getCurrentEpoch s := by rw [tEq]; rfl
  have pendingT : t.pendingConsolidations electra = s.pendingConsolidations electra := by
    rw [tEq]
    rfl
  have exitT :
      t.earliestExitEpoch electra = run.epoch ∧ t.exitBalanceToConsume electra = run.left := by
    rw [tEq]
    exact ⟨rfl, rfl⟩
  have consolidationT :
      t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra ∧
      t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra := by
    rw [tEq]
    exact ⟨rfl, rfl⟩
  clear tEq set
  obtain ⟨landed, effective, sizeT, excess⟩ :=
    exitWritten below read far validatorsT balancesT epochT
  have pending : pendingLifts t = pendingLifts s := by
    unfold pendingLifts sourceLift
    simp only [electra, ↓reduceDIte, pendingT, effective, balancesT]
  have lifts : liftsLeft t high ≤ liftsLeft s high + bookingExcess s index.toNat := by
    unfold liftsLeft
    rw [pending, sizeT]
    omega
  unfold ChargeStep chargePotential
  simp only [electra, ↓reduceDIte, exitT.1, exitT.2, consolidationT.1, consolidationT.2, epochT]
  rw [epochT] at landed
  omega

/-- From Electra, queueing a consolidation is a charge step, with no departure.

The consolidation queue lands the effective balance of the source in the window only if it has room.

The new pending consolidation can lift its target by the source's balance or effective balance.

The larger is the effective balance of the source, and its balance above it.

The source can also rise by hysteresis up to its balance, so the step credits that balance twice.

The source must have no exit, and the window must end before `FAR_FUTURE_EPOCH`.

The consolidation churn must be within its envelope. -/
theorem ChargeStep.queueConsolidation {config : Config} {budget high : Nat}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (below : high < 2 ^ 64 - 1)
    (envelope : ∀ churn, getConsolidationChurnLimit config s = .ok churn →
      churn.toNat ≤ consolidationChurnEnvelope config budget)
    (read : s.validators.data[sourceIndex.toNat]? = some source)
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    (ok : Consensus.queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    ChargeStep config budget high s t 0
      (source.effectiveBalance.toNat + 2 * bookingExcess s sourceIndex.toNat) := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨inside, writtenEq⟩ := setValidator_ok run.writtenOk
  have pendingData := appendWithinLimit_data run.pendingOk
  -- The consolidation queue spends its room by at least what the source lands in the window.
  have first := (computeActivationExitEpoch_ok_iff.mp run.churn.firstEpochOk).2
  have room := queueRoom_churnQueue (churn := consolidationChurnEnvelope config budget)
    (high := high) (low := (getCurrentEpoch s).toNat + 1)
    run.churn.placed (by omega) (envelope _ run.churn.perEpochChurnOk)
  have validatorsT : (run.result).validators.data = (s.validators.set sourceIndex.toNat
      { source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal }
      inside).data := by
    show run.written.validators.data = _
    rw [writtenEq]
    rfl
  have balancesT : (run.result).balances = s.balances := by
    show run.written.balances = _
    rw [writtenEq]
    rfl
  have epochT : getCurrentEpoch run.result = getCurrentEpoch s := by
    show getCurrentEpoch run.written = _
    rw [writtenEq]
    rfl
  have pendingT : run.pending.data.toList =
      (s.pendingConsolidations electra).data.toList ++ [⟨sourceIndex, targetIndex⟩] := by
    rw [pendingData, writtenEq]
    simp [BeaconState.putValidator]
  have exitT : run.written.earliestExitEpoch electra = s.earliestExitEpoch electra ∧
      run.written.exitBalanceToConsume electra = s.exitBalanceToConsume electra := by
    rw [writtenEq]
    exact ⟨rfl, rfl⟩
  have consolidationT : run.written.earliestConsolidationEpoch electra = run.churn.epoch ∧
      run.written.consolidationBalanceToConsume electra = run.churn.left := by
    rw [writtenEq]
    exact ⟨rfl, rfl⟩
  obtain ⟨landed, effective, sizeT, excess⟩ :=
    exitWritten below read far validatorsT balancesT epochT
  -- The new pending consolidation can lift its target by its source.
  have pending : pendingLifts run.result = pendingLifts s + sourceLift s sourceIndex.toNat := by
    have writtenBalances : run.written.balances = s.balances := by
      rw [writtenEq]
      rfl
    unfold pendingLifts sourceLift
    simp only [electra, ↓reduceDIte, pendingT, List.map_append, List.sum_append, effective,
      writtenBalances, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  -- That lift is the effective balance of the source and its balance above it.
  have lift : sourceLift s sourceIndex.toNat ≤
      source.effectiveBalance.toNat + bookingExcess s sourceIndex.toNat := by
    unfold sourceLift bookingExcess
    rw [read]
    cases s.balances.data[sourceIndex.toNat]? with
    | none => simp
    | some b =>
      simp only [Option.map_some, Option.getD_some]
      omega
  have lifts : liftsLeft run.result high ≤
      liftsLeft s high + source.effectiveBalance.toNat +
        2 * bookingExcess s sourceIndex.toNat := by
    unfold liftsLeft
    rw [pending, sizeT]
    omega
  unfold ChargeStep chargePotential
  simp only [electra, ↓reduceDIte, exitT.1, exitT.2, consolidationT.1, consolidationT.2, epochT]
  rw [epochT] at landed
  omega

/-- From Electra, a switch to compounding credentials is a charge step, with no departure.

It writes only credentials, and it lowers a balance above `MIN_ACTIVATION_BALANCE` to it. -/
theorem ChargeStep.switchToCompoundingValidator {config : Config} {budget high : Nat}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.switchToCompoundingValidator s electra index = .ok t) :
    ChargeStep config budget high s t 0 0 := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  have read := getValidator_eq_ok_iff.mp run.validatorOk
  obtain ⟨inside, switched⟩ := setValidator_ok run.switchedOk
  obtain ⟨queue, queued⟩ := queueExcessActiveBalance_steps run.queuedOk
  have validatorsQ : queue.result.validators = run.switched.validators := by
    rw [queue.result_writes]
  have queuesQ : ∀ electra : .pectra ≤ fork,
      queue.result.pendingConsolidations electra = run.switched.pendingConsolidations electra ∧
        queue.result.earliestExitEpoch electra = run.switched.earliestExitEpoch electra ∧
        queue.result.exitBalanceToConsume electra = run.switched.exitBalanceToConsume electra ∧
        queue.result.earliestConsolidationEpoch electra =
          run.switched.earliestConsolidationEpoch electra ∧
        queue.result.consolidationBalanceToConsume electra =
          run.switched.consolidationBalanceToConsume electra ∧
        queue.result.slot = run.switched.slot := by
    intro _
    rw [queue.result_writes]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- The switch writes the credentials of one record, and the queueing writes no record.
  have readT : ∀ j, run.queued.validators.data[j]? =
      if index.toNat = j then
        some { run.validator with withdrawalCredentials :=
          run.validator.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] }
      else s.validators.data[j]? := by
    intro j
    rw [queued, validatorsQ, switched]
    simp only [BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set]
  have balancesS : run.switched.balances = s.balances := by
    rw [switched]
    rfl
  have balanceRead : s.balances.data[index.toNat]? = some queue.balance := by
    rw [← balancesS]
    exact getBalance_eq_ok_iff.mp queue.balanceOk
  have balancesT : ∀ j, run.queued.balances.data[j]? =
      if j = index.toNat then some (min queue.balance preset.MIN_ACTIVATION_BALANCE)
      else s.balances.data[j]? := by
    intro j
    rw [queued, queue.getElem?_balances_result, balancesS]
  have same : ∀ electra : .pectra ≤ fork,
      run.queued.pendingConsolidations electra = s.pendingConsolidations electra ∧
        run.queued.earliestExitEpoch electra = s.earliestExitEpoch electra ∧
        run.queued.exitBalanceToConsume electra = s.exitBalanceToConsume electra ∧
        run.queued.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra ∧
        run.queued.consolidationBalanceToConsume electra =
          s.consolidationBalanceToConsume electra := by
    intro electra
    obtain ⟨a, b, c, d, e, -⟩ := queuesQ electra
    rw [queued, a, b, c, d, e, switched]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have epoch : getCurrentEpoch run.queued = getCurrentEpoch s := by
    have slot := (queuesQ electra).2.2.2.2.2
    unfold getCurrentEpoch
    rw [queued, slot, switched]
    rfl
  have low : (min queue.balance preset.MIN_ACTIVATION_BALANCE).toNat ≤ queue.balance.toNat := by
    rw [UInt64.min_def]
    split
    · exact Nat.le_refl _
    · rename_i above
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp above))
  refine ChargeStep.of_keys (fun j => ?_) (fun j => ?_) (fun j => ?_) epoch same
  · rw [readT]
    split
    · rename_i here
      subst here
      rw [read]
      rfl
    · rfl
  · unfold excessAt
    rw [readT, balancesT, epoch]
    by_cases here : j = index.toNat
    · subst here
      simp only [↓reduceIte, read, balanceRead]
      split <;> omega
    · rw [ite_eq_right (Ne.symm here), ite_eq_right here]
  · -- The queueing only lowers the balance of the validator.
    rw [balancesT]
    by_cases here : j = index.toNat
    · subst here
      simpa only [↓reduceIte, balanceRead, Option.map_some, Option.getD_some] using low
    · rw [ite_eq_right here]

/-- The update of the effective balance of one validator is a charge step, with no credit.

A rise is at most the balance above the effective balance, which the excesses give up.

A fall lowers the stake in the window by what it adds to the excesses.

The pending lifts read the larger of the balance and the effective balance, which does not rise. -/
theorem ChargeStep.updateEffectiveBalance {config : Config} {budget high : Nat}
    {s t : BeaconState preset fork} {index : Nat}
    (ok : Consensus.updateEffectiveBalance s index = .ok t) :
    ChargeStep config budget high s t 0 0 := by
  simp only [Consensus.updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, b, balanceOk, eb, updated, set⟩ := ok
  have read := getValidatorAt_eq_ok_iff.mp found
  have balanceRead := getBalanceAt_eq_ok_iff.mp balanceOk
  have le := updatedEffectiveBalance_le_max updated
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  let w : Validator := { v with effectiveBalance := eb }
  have wEB : w.effectiveBalance.toNat = eb.toNat := rfl
  have readT : ∀ j, (s.putValidator index inside w).validators.data[j]? =
      if index = j then some w else s.validators.data[j]? := by
    intro j
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set]
  -- The window and the excesses test the same epochs, which the update keeps.
  let cond : Bool := v.activationEpoch != FAR_FUTURE_EPOCH &&
    decide ((getCurrentEpoch s).toNat ≤ v.exitEpoch.toNat) && decide (v.exitEpoch.toNat ≤ high)
  have stake := sum_filter_set_eq (·.effectiveBalance.toNat)
    (fun u : Validator => u.activationEpoch != FAR_FUTURE_EPOCH &&
      decide ((getCurrentEpoch s).toNat ≤ u.exitEpoch.toNat) && decide (u.exitEpoch.toNat ≤ high))
    w s.validators.data.toList index v (by simpa using read)
  have stakeT : windowStake (s.putValidator index inside w) (getCurrentEpoch s).toNat high =
      (((s.validators.data.toList.set index w).filter fun u : Validator =>
        u.activationEpoch != FAR_FUTURE_EPOCH &&
          decide ((getCurrentEpoch s).toNat ≤ u.exitEpoch.toNat) &&
            decide (u.exitEpoch.toNat ≤ high)).map (·.effectiveBalance.toNat)).sum := by
    unfold windowStake
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.toList_set]
  have excess := sum_range_change (excessAt (s.putValidator index inside w) high)
    (excessAt s high) index (fun j other => by
      unfold excessAt
      rw [readT, ite_eq_right (Ne.symm other)]
      rfl) s.validators.data.size inside
  have mineT : excessAt (s.putValidator index inside w) high index =
      if cond then b.toNat - eb.toNat else 0 := by
    unfold excessAt
    rw [readT, ite_eq_left rfl]
    simp only [BeaconState.putValidator, balanceRead, getCurrentEpoch]
    rfl
  have mineS : excessAt s high index = if cond then b.toNat - v.effectiveBalance.toNat else 0 := by
    unfold excessAt
    rw [read, balanceRead]
  -- No source lifts more.
  have sources : ∀ j, sourceLift (s.putValidator index inside w) j ≤ sourceLift s j := by
    intro j
    unfold sourceLift
    rw [readT]
    split
    · rename_i here
      subst here
      simp only [BeaconState.putValidator, read, balanceRead, Option.map_some, Option.getD_some]
      omega
    · exact Nat.le_refl _
  have sizeT : (s.putValidator index inside w).validators.data.size = s.validators.data.size := by
    simp [BeaconState.putValidator]
  have epochT : getCurrentEpoch (s.putValidator index inside w) = getCurrentEpoch s := rfl
  have pending : pendingLifts (s.putValidator index inside w) ≤ pendingLifts s := by
    unfold pendingLifts
    split
    · exact sum_map_le _ _ (fun p => sources _) _
    · exact Nat.le_refl _
  have window : windowStake (s.putValidator index inside w) (getCurrentEpoch s).toNat high +
      (if cond then v.effectiveBalance.toNat else 0) =
        windowStake s (getCurrentEpoch s).toNat high + (if cond then eb.toNat else 0) := by
    rw [stakeT]
    exact stake
  have lifts : liftsLeft (s.putValidator index inside w) high +
      (if cond then b.toNat - v.effectiveBalance.toNat else 0) ≤
        liftsLeft s high + (if cond then b.toNat - eb.toNat else 0) := by
    unfold liftsLeft
    rw [sizeT, ← mineT, ← mineS]
    omega
  show ChargeStep config budget high s (s.putValidator index inside w) 0 0
  unfold ChargeStep chargePotential
  rw [epochT]
  have queues : (if electra : Fork.pectra ≤ fork then
      queueRoom ((s.putValidator index inside w).earliestExitEpoch electra).toNat
          ((s.putValidator index inside w).exitBalanceToConsume electra).toNat
          (exitChurnEnvelope config budget) ((getCurrentEpoch s).toNat + 1) high +
        queueRoom ((s.putValidator index inside w).earliestConsolidationEpoch electra).toNat
          ((s.putValidator index inside w).consolidationBalanceToConsume electra).toNat
          (consolidationChurnEnvelope config budget) ((getCurrentEpoch s).toNat + 1) high
      else 0) = (if electra : Fork.pectra ≤ fork then
      queueRoom (s.earliestExitEpoch electra).toNat (s.exitBalanceToConsume electra).toNat
          (exitChurnEnvelope config budget) ((getCurrentEpoch s).toNat + 1) high +
        queueRoom (s.earliestConsolidationEpoch electra).toNat
          (s.consolidationBalanceToConsume electra).toNat
          (consolidationChurnEnvelope config budget) ((getCurrentEpoch s).toNat + 1) high
      else 0) := rfl
  rw [queues]
  by_cases hc : cond = true
  · rw [ite_eq_left hc, ite_eq_left hc] at window lifts
    omega
  · rw [ite_eq_right hc, ite_eq_right hc] at window lifts
    omega

/-- From Electra, a consolidation request is a charge step, with no departure.

A request that queues a consolidation credits its source as `ChargeStep.queueConsolidation` does.

Every other request credits nothing.

The window must end before `FAR_FUTURE_EPOCH`.

The consolidation churn must be within its envelope. -/
theorem ChargeStep.processConsolidationRequest {config : Config} {budget high : Nat}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (below : high < 2 ^ 64 - 1)
    (envelope : ∀ churn, getConsolidationChurnLimit config s = .ok churn →
      churn.toNat ≤ consolidationChurnEnvelope config budget)
    (ok : Consensus.processConsolidationRequest config s electra request = .ok t) :
    ∃ credits, ChargeStep config budget high s t 0 credits ∧
      (credits = 0 ∨ ∃ (sourceIndex : ValidatorIndex) (source : Validator),
        s.validators.data[sourceIndex.toNat]? = some source ∧
          credits = source.effectiveBalance.toNat + 2 * bookingExcess s sourceIndex.toNat) := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, _, _, accepted, queued⟩
  · exact ⟨0, ChargeStep.of_same rfl rfl rfl fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl rfl⟩
  · exact ⟨0, ChargeStep.switchToCompoundingValidator switched, .inl rfl⟩
  · exact ⟨_, ChargeStep.queueConsolidation electra below envelope accepted.sourceAt
      accepted.sourceStays queued, .inr ⟨sourceIndex, source, accepted.sourceAt, rfl⟩⟩

/-- The credit of the activation of the validator at a position, which a seat booking can write.

A validator with an exit but no activation enters the window and the lifts when it activates.

It credits its effective balance and its balance above it. -/
def entryCredit (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]? with
  | some v =>
    if v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH then
      v.effectiveBalance.toNat + bookingExcess state position
    else 0
  | none => 0

/-- From PQ, a seat booking is a charge step, with no departure.

It spends consolidation churn, which lands nothing, and may activate the validator.

The step credits that activation by `entryCredit`.

A replacement is a booking with a write to the attester records, which a charge does not read.

The window must end before `FAR_FUTURE_EPOCH`.

The consolidation churn must be within its envelope. -/
theorem ChargeStep.moveToAttestingSet {config : Config} {budget high : Nat}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {index : ValidatorIndex}
    {balance : Gwei} {epoch : Epoch} (below : high < 2 ^ 64 - 1)
    (envelope : ∀ churn, getConsolidationChurnLimit config s = .ok churn →
      churn.toNat ≤ consolidationChurnEnvelope config budget)
    (ok : Consensus.moveToAttestingSet config s pq index balance = .ok (t, epoch)) :
    ChargeStep config budget high s t 0 (entryCredit s index.toNat) := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨v, read, each⟩ := moveToAttestingSet_validators ok
  unfold Consensus.moveToAttestingSet at ok
  obtain ⟨⟨booked, e⟩, churned, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churned
  simp only [ConsolidationChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  -- The booking spends the room of the consolidation queue.
  have first := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  have room := queueRoom_churnQueue (churn := consolidationChurnEnvelope config budget)
    (high := high) (low := (getCurrentEpoch s).toNat + 1)
    run.placed (by omega) (envelope _ run.perEpochChurnOk)
  -- The booking writes no balance, exit queue or pending consolidation, and keeps the slot.
  have fields : t.balances = s.balances ∧ getCurrentEpoch t = getCurrentEpoch s ∧
      t.pendingConsolidations electra = s.pendingConsolidations electra ∧
      t.earliestExitEpoch electra = s.earliestExitEpoch electra ∧
      t.exitBalanceToConsume electra = s.exitBalanceToConsume electra ∧
      t.earliestConsolidationEpoch electra = run.epoch ∧
      t.consolidationBalanceToConsume electra = run.left := by
    obtain ⟨w, -, rest⟩ := bind_ok_iff.mp rest
    split at rest
    · obtain ⟨u, set, rest⟩ := bind_ok_iff.mp rest
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, -⟩ := rest
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, -⟩ := rest
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨balancesT, epochT, pendingT, exitT, exitLeftT, consolidationT, consolidationLeftT⟩ :=
    fields
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  -- The booking writes the activation epoch of the validator, if it has none.
  have listT : t.validators.data.toList = s.validators.data.toList.set index.toNat
      (if v.activationEpoch = FAR_FUTURE_EPOCH then { v with activationEpoch := epoch }
        else v) := by
    refine List.ext_getElem? fun j => ?_
    rw [Array.getElem?_toList, each j, List.getElem?_set, Array.getElem?_toList]
    by_cases here : j = index.toNat
    · subst here
      simp [inside]
    · simp [here, Ne.symm here]
  have sizeT : t.validators.data.size = s.validators.data.size := by
    simpa using congrArg List.length listT
  have effective : ∀ j : Nat,
      (t.validators.data[j]?).map (fun x : Validator => x.effectiveBalance.toNat) =
      (s.validators.data[j]?).map (fun x : Validator => x.effectiveBalance.toNat) := by
    intro j
    rw [each j]
    split
    · rename_i here
      subst here
      rw [read]
      split <;> rfl
    · rfl
  have pending : pendingLifts t = pendingLifts s := by
    unfold pendingLifts sourceLift
    simp only [electra, ↓reduceDIte, pendingT, effective, balancesT]
  by_cases act : v.activationEpoch = FAR_FUTURE_EPOCH
  · -- The validator activates: it lands in the window and lifts only if it has an exit.
    have credit : entryCredit s index.toNat = if v.exitEpoch ≠ FAR_FUTURE_EPOCH then
        v.effectiveBalance.toNat + bookingExcess s index.toNat else 0 := by
      unfold entryCredit
      simp only [read, act, true_and]
    have landed : windowStake t (getCurrentEpoch s).toNat high ≤
        windowStake s (getCurrentEpoch s).toNat high +
          (if v.exitEpoch ≠ FAR_FUTURE_EPOCH then v.effectiveBalance.toNat else 0) := by
      unfold windowStake
      rw [listT, ite_eq_left act]
      refine (sum_filter_set_le _ _ _ _ index.toNat (fun a member => ?_)).trans
        (Nat.add_le_add_left ?_ _)
      · have atIndex : s.validators.data.toList[index.toNat]? = some v := by
          simpa using read
        rw [atIndex, Option.mem_some_iff] at member
        subst member
        simp [act]
      · split
        · rename_i kept
          simp only [Bool.and_eq_true, decide_eq_true_eq] at kept
          by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
          · have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
            rw [far, farNat] at kept
            omega
          · simp only [far, ne_eq, not_false_eq_true, ↓reduceIte, Nat.le_refl]
        · exact Nat.zero_le _
    have others : ∀ j, j ≠ index.toNat → excessAt t high j ≤ excessAt s high j := by
      intro j other
      unfold excessAt
      rw [each j, ite_eq_right other, balancesT, epochT]
    have mine : excessAt t high index.toNat ≤
        (if v.exitEpoch ≠ FAR_FUTURE_EPOCH then bookingExcess s index.toNat else 0) := by
      unfold excessAt bookingExcess
      rw [each, ite_eq_left rfl, read, balancesT, ite_eq_left act]
      cases s.balances.data[index.toNat]? with
      | none => simp
      | some b =>
        by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
        · have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
          simp only [far, ne_eq, not_true_eq_false, ↓reduceIte]
          split
          · rename_i kept
            simp only [Bool.and_eq_true, decide_eq_true_eq, farNat] at kept
            omega
          · exact Nat.le_refl _
        · simp only [far, ne_eq, not_false_eq_true, ↓reduceIte]
          simp
          split <;> omega
    have old : excessAt s high index.toNat = 0 := by
      unfold excessAt
      rw [read]
      split <;> simp_all
    have excess := sum_range_le_of_ne (excessAt t high) (excessAt s high) index.toNat others
      s.validators.data.size
    have lifts : liftsLeft t high ≤ liftsLeft s high +
        (if v.exitEpoch ≠ FAR_FUTURE_EPOCH then bookingExcess s index.toNat else 0) := by
      unfold liftsLeft
      rw [pending, sizeT]
      split at excess <;> omega
    unfold ChargeStep chargePotential
    simp only [electra, ↓reduceDIte, exitT, exitLeftT, consolidationT, consolidationLeftT, epochT,
      credit]
    split at landed <;> split at lifts <;> simp_all <;> omega
  · -- The validator is already active, so only the room of the queue changes.
    have dataT : t.validators.data = s.validators.data := by
      apply Array.ext'
      rw [listT, ite_eq_right act]
      refine List.ext_getElem? fun j => ?_
      rw [List.getElem?_set]
      by_cases here : index.toNat = j
      · subst here
        simp only [Array.getElem?_toList, read, Array.length_toList, inside, ↓reduceIte]
      · simp [here]
    have credit : entryCredit s index.toNat = 0 := by
      unfold entryCredit
      simp only [read, act, false_and, ↓reduceIte]
    have sameExcess : excessAt t high = excessAt s high := by
      funext j
      unfold excessAt
      rw [dataT, balancesT, epochT]
    have lifts : liftsLeft t high = liftsLeft s high := by
      unfold liftsLeft
      rw [pending, sizeT, sameExcess]
    have stake : windowStake t (getCurrentEpoch s).toNat high =
        windowStake s (getCurrentEpoch s).toNat high := by
      unfold windowStake
      rw [dataT]
    unfold ChargeStep chargePotential
    simp only [electra, ↓reduceDIte, exitT, exitLeftT, consolidationT, consolidationLeftT, epochT,
      credit, lifts, stake]
    omega

/-- Two charge steps make one, with the departures and the credits of both. -/
theorem ChargeStep.trans {config : Config} {budget high : Nat} {f g h : Base.Fork}
    {s : BeaconState preset f} {m : BeaconState preset g} {t : BeaconState preset h}
    {d1 d2 c1 c2 : Nat} (one : ChargeStep config budget high s m d1 c1)
    (two : ChargeStep config budget high m t d2 c2) :
    ChargeStep config budget high s t (d1 + d2) (c1 + c2) := by
  unfold ChargeStep at *
  omega

/-- The update of the effective balances is a charge step, with no departure and no credit. -/
theorem ChargeStep.processEffectiveBalanceUpdates {config : Config} {budget high : Nat}
    {s t : BeaconState preset fork}
    (ok : Consensus.processEffectiveBalanceUpdates s = .ok t) :
    ChargeStep config budget high s t 0 0 := by
  unfold Consensus.processEffectiveBalanceUpdates at ok
  generalize List.range s.validators.data.size = positions at ok
  induction positions generalizing s with
  | nil =>
    cases ok
    exact ChargeStep.of_same rfl rfl rfl fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons index rest ih =>
    obtain ⟨middle, first, rest⟩ := bind_ok_iff.mp ok
    simpa using ChargeStep.trans (ChargeStep.updateEffectiveBalance first) (ih rest)

/-! ## The pass of the pending consolidations -/

/-- The stake that the chained pairs of the entries a pass reads can lift.

It starts from bounds on the lifts of their sources.

In a chained pair the target of one consolidation is the source of a later one.

The pass moves at most the lift of a source, and its target lifts each later entry from it by that.

The target's lift then grows by that stake, for the entries after it. -/
def chainCreditFrom : Nat → List PendingConsolidation → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | _, [], _ => 0
  | read + 1, p :: rest, lift =>
    lift p.sourceIndex.toNat * (rest.filter (·.sourceIndex.toNat == p.targetIndex.toNat)).length +
      chainCreditFrom read rest fun j =>
        if j = p.targetIndex.toNat then lift j + lift p.sourceIndex.toNat else lift j

/-- The stake that the chained pairs of a queue can lift when a pass reads its first entries.

It starts from the lifts of a state. -/
def chainCredit (state : BeaconState preset fork) (read : Nat)
    (queue : List PendingConsolidation) : Nat :=
  chainCreditFrom read queue (sourceLift state)

/-- What the validator at a position adds to the window and to the excesses together.

It is the larger of its balance and its effective balance, if its exit is in the window. -/
private def windowValue (high : Nat) (state : BeaconState preset fork) (j : Nat) : Nat :=
  match state.validators.data[j]? with
  | some v =>
    if v.activationEpoch != FAR_FUTURE_EPOCH &&
        decide ((getCurrentEpoch state).toNat ≤ v.exitEpoch.toNat) &&
        decide (v.exitEpoch.toNat ≤ high) then sourceLift state j else 0
  | none => 0

/-- A filtered sum of a list is a sum over its positions. -/
private theorem sum_filter_eq_range {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ l : List α, ((l.filter p).map f).sum =
      ((List.range l.length).map fun j =>
        match l[j]? with
        | some a => if p a then f a else 0
        | none => 0).sum
  | [] => rfl
  | a :: rest => by
    have ih := sum_filter_eq_range p f rest
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.map_map, List.getElem?_cons_zero]
    have shifted : (List.map ((fun j => match (a :: rest)[j]? with
        | some a => if p a then f a else 0
        | none => 0) ∘ Nat.succ) (List.range rest.length)) =
        List.map (fun j => match rest[j]? with
          | some a => if p a then f a else 0
          | none => 0) (List.range rest.length) := by
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, List.getElem?_cons_succ]
    rw [shifted, ← ih]
    by_cases kept : p a = true <;> simp [kept]

/-- Two sums over the same positions add pointwise. -/
private theorem sum_range_add (g h : Nat → Nat) :
    ∀ n, ((List.range n).map g).sum + ((List.range n).map h).sum =
      ((List.range n).map fun j => g j + h j).sum
  | 0 => rfl
  | n + 1 => by
    have ih := sum_range_add g h n
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

/-- The window and the excesses of a state are the sum of what each validator adds to both. -/
private theorem windowStake_add_excesses (high : Nat) (state : BeaconState preset fork) :
    windowStake state (getCurrentEpoch state).toNat high +
        ((List.range state.validators.data.size).map (excessAt state high)).sum =
      ((List.range state.validators.data.size).map (windowValue high state)).sum := by
  unfold windowStake
  rw [sum_filter_eq_range, Array.length_toList, sum_range_add]
  congr 1
  apply List.map_congr_left
  intro j _
  unfold excessAt windowValue sourceLift
  rw [Array.getElem?_toList]
  cases hv : state.validators.data[j]? with
  | none => rfl
  | some v =>
    cases hb : state.balances.data[j]? with
    | none =>
      simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none]
      split <;> omega
    | some b =>
      simp only [Option.map_some, Option.getD_some]
      split <;> omega

/-- A sum over positions that rises at only one position, by at most an amount, rises by at most it.
-/
private theorem sum_range_le_add (g h : Nat → Nat) (i d : Nat)
    (others : ∀ j, j ≠ i → g j ≤ h j) (here : g i ≤ h i + d) :
    ∀ n, ((List.range n).map g).sum ≤ ((List.range n).map h).sum + d
  | 0 => by simp
  | n + 1 => by
    have ih := sum_range_le_add g h i d others here n
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases at_ : n = i
    · subst at_
      have rest : ((List.range n).map g).sum ≤ ((List.range n).map h).sum :=
        sum_map_le_of_mem (fun j member => others j (Nat.ne_of_lt (List.mem_range.mp member)))
      omega
    · have := others n at_
      omega
where
  sum_map_le_of_mem {g h : Nat → Nat} {l : List Nat} (le : ∀ j ∈ l, g j ≤ h j) :
      (l.map g).sum ≤ (l.map h).sum := by
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have := le a (by simp)
      have := ih (fun j member => le j (by simp [member]))
      omega

/-- A sum over a list rises by at most an amount for each entry whose key is set. -/
private theorem sum_map_le_count {α : Type} (f g : α → Nat) (key : α → Bool) (d : Nat)
    (le : ∀ a, f a ≤ g a + if key a then d else 0) :
    ∀ l : List α, (l.map f).sum ≤ (l.map g).sum + d * (l.filter key).length
  | [] => by simp
  | a :: rest => by
    have ih := sum_map_le_count f g key d le rest
    have here := le a
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases k : key a = true
    · simp only [k, ↓reduceIte, List.length_cons, Nat.mul_add, Nat.mul_one] at here ⊢
      omega
    · simp only [k, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at here ⊢
      omega

/-- With distinct sources, a target is the source of at most one later entry. -/
private theorem filter_source_length_le {rest : List PendingConsolidation} {j : Nat}
    (distinct : (rest.map (·.sourceIndex.toNat)).Nodup) :
    (rest.filter (·.sourceIndex.toNat == j)).length ≤ 1 := by
  induction rest with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at distinct
    obtain ⟨fresh, distinct⟩ := distinct
    have ih := ih distinct
    by_cases at_ : q.sourceIndex.toNat = j
    · have none : (rest.filter (·.sourceIndex.toNat == j)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro r member same
        simp only [beq_iff_eq] at same
        exact fresh ⟨r, member, same.trans at_.symm⟩
      simp [at_, none]
    · simp [at_, ih]

/-- With distinct sources, the chain credit of a pass is at most the entries it reads times a sum.

The sum is of the lifts at the start of their sources.

A chain inside the pass carries each lift on to the next entry, at most once per entry read. -/
theorem chainCreditFrom_le_mul {lift : Nat → Nat} :
    ∀ (read : Nat) (L : List PendingConsolidation), (L.map (·.sourceIndex.toNat)).Nodup →
      chainCreditFrom read L lift ≤
        read * ((L.take read).map fun p => lift p.sourceIndex.toNat).sum
  | 0, _, _ => by simp [chainCreditFrom]
  | _ + 1, [], _ => by simp [chainCreditFrom]
  | read + 1, p :: rest, distinct => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨fresh, distinct'⟩ := distinct
    have once := filter_source_length_le (j := p.targetIndex.toNat) distinct'
    have ih := chainCreditFrom_le_mul (lift := fun j => if j = p.targetIndex.toNat then
      lift j + lift p.sourceIndex.toNat else lift j) read rest distinct'
    -- The grown lifts add the source's lift to at most one later source.
    have grown : ((rest.take read).map fun q => (fun j => if j = p.targetIndex.toNat then
        lift j + lift p.sourceIndex.toNat else lift j) q.sourceIndex.toNat).sum ≤
        ((rest.take read).map fun q => lift q.sourceIndex.toNat).sum +
          lift p.sourceIndex.toNat := by
      have takeOnce : ((rest.take read).filter (·.sourceIndex.toNat == p.targetIndex.toNat)).length
          ≤ 1 := by
        refine Nat.le_trans ?_ once
        exact (List.take_sublist read rest).filter _ |>.length_le
      have := sum_map_le_count
        (fun q : PendingConsolidation => (fun j => if j = p.targetIndex.toNat then
          lift j + lift p.sourceIndex.toNat else lift j) q.sourceIndex.toNat)
        (fun q => lift q.sourceIndex.toNat)
        (·.sourceIndex.toNat == p.targetIndex.toNat) (lift p.sourceIndex.toNat)
        (fun q => by
          dsimp only
          by_cases at_ : q.sourceIndex.toNat = p.targetIndex.toNat
          · simp [at_]
          · simp [at_]) (rest.take read)
      have bound : lift p.sourceIndex.toNat *
          ((rest.take read).filter (·.sourceIndex.toNat == p.targetIndex.toNat)).length ≤
          lift p.sourceIndex.toNat := by
        simpa using Nat.mul_le_mul_left (lift p.sourceIndex.toNat) takeOnce
      omega
    have here : lift p.sourceIndex.toNat *
        (rest.filter (·.sourceIndex.toNat == p.targetIndex.toNat)).length ≤
        lift p.sourceIndex.toNat := by
      simpa using Nat.mul_le_mul_left (lift p.sourceIndex.toNat) once
    simp only [chainCreditFrom, List.take_succ_cons, List.map_cons, List.sum_cons]
    have scaled := Nat.mul_le_mul_left read grown
    rw [Nat.mul_add] at scaled
    dsimp only at scaled ih
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

/-- With distinct sources and no chain inside the pass, the chain credit is at most a sum of lifts.

The sum is of the lifts at the start of the sources the pass reads.

No chain inside the pass means that no entry read has an earlier entry's target as its source. -/
theorem chainCreditFrom_le_sum {lift : Nat → Nat} :
    ∀ (read : Nat) (L : List PendingConsolidation), (L.map (·.sourceIndex.toNat)).Nodup →
      (L.take read).Pairwise (fun p q => q.sourceIndex.toNat ≠ p.targetIndex.toNat) →
      chainCreditFrom read L lift ≤ ((L.take read).map fun p => lift p.sourceIndex.toNat).sum
  | 0, _, _, _ => by simp [chainCreditFrom]
  | _ + 1, [], _, _ => by simp [chainCreditFrom]
  | read + 1, p :: rest, distinct, apart => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨-, distinct'⟩ := distinct
    simp only [List.take_succ_cons, List.pairwise_cons] at apart
    obtain ⟨later, apart'⟩ := apart
    have once := filter_source_length_le (j := p.targetIndex.toNat) distinct'
    have ih := chainCreditFrom_le_sum (lift := fun j => if j = p.targetIndex.toNat then
      lift j + lift p.sourceIndex.toNat else lift j) read rest distinct' apart'
    -- No later entry read has the target as its source, so the grown lifts read the same.
    have same : ((rest.take read).map fun q => (fun j => if j = p.targetIndex.toNat then
        lift j + lift p.sourceIndex.toNat else lift j) q.sourceIndex.toNat) =
        (rest.take read).map fun q => lift q.sourceIndex.toNat := by
      apply List.map_congr_left
      intro q member
      dsimp only
      rw [ite_eq_right (later q member)]
    rw [same] at ih
    have here := Nat.mul_le_mul_left (lift p.sourceIndex.toNat) once
    simp only [chainCreditFrom, List.take_succ_cons, List.map_cons, List.sum_cons]
    omega

/-- What the pass keeps: the slot, the size of the registry and the epochs of each validator.

It also keeps the two queues and the pending consolidations. -/
private def PassFrame (a m : BeaconState preset fork) : Prop :=
  m.slot = a.slot ∧ m.validators.data.size = a.validators.data.size ∧
    (∀ j : Nat,
      (m.validators.data[j]?).map (fun v : Validator => (v.activationEpoch, v.exitEpoch)) =
        (a.validators.data[j]?).map (fun v : Validator => (v.activationEpoch, v.exitEpoch))) ∧
    ∀ electra : .pectra ≤ fork,
      m.pendingConsolidations electra = a.pendingConsolidations electra ∧
        m.earliestExitEpoch electra = a.earliestExitEpoch electra ∧
        m.exitBalanceToConsume electra = a.exitBalanceToConsume electra ∧
        m.earliestConsolidationEpoch electra = a.earliestConsolidationEpoch electra ∧
        m.consolidationBalanceToConsume electra = a.consolidationBalanceToConsume electra

private theorem PassFrame.refl (a : BeaconState preset fork) : PassFrame a a :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem PassFrame.trans {a b c : BeaconState preset fork} (one : PassFrame a b)
    (two : PassFrame b c) : PassFrame a c := by
  obtain ⟨s1, z1, k1, q1⟩ := one
  obtain ⟨s2, z2, k2, q2⟩ := two
  refine ⟨s2.trans s1, z2.trans z1, fun j => (k2 j).trans (k1 j), fun electra => ?_⟩
  obtain ⟨a1, b1, c1, d1, e1⟩ := q1 electra
  obtain ⟨a2, b2, c2, d2, e2⟩ := q2 electra
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1⟩

/-- Under a frame, the value of a position rises by at most the rise of its lift. -/
private theorem windowValue_le {high : Nat} {a m : BeaconState preset fork}
    (frame : PassFrame a m) (j : Nat) :
    windowValue high m j ≤ windowValue high a j + (sourceLift m j - sourceLift a j) := by
  obtain ⟨slot, -, keys, -⟩ := frame
  have epoch : getCurrentEpoch m = getCurrentEpoch a := by
    unfold getCurrentEpoch
    rw [slot]
  have key := keys j
  unfold windowValue
  rw [epoch]
  cases ha : a.validators.data[j]? <;> cases hm : m.validators.data[j]? <;>
    simp only [ha, hm, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at key
  · exact Nat.zero_le _
  · rename_i va vm
    dsimp only
    rw [key.1, key.2]
    split <;> omega

/-- The value of a pass state, from the window, the excesses and the lifts of a list. -/
private theorem passValues_le {high : Nat} {a m : BeaconState preset fork} {i d : Nat}
    (frame : PassFrame a m) (others : ∀ j, j ≠ i → sourceLift m j ≤ sourceLift a j)
    (here : sourceLift m i ≤ sourceLift a i + d) (rest : List PendingConsolidation) :
    ((List.range m.validators.data.size).map (windowValue high m)).sum ≤
        ((List.range a.validators.data.size).map (windowValue high a)).sum + d ∧
      (rest.map fun p => sourceLift m p.sourceIndex.toNat).sum ≤
        (rest.map fun p => sourceLift a p.sourceIndex.toNat).sum +
          d * (rest.filter (·.sourceIndex.toNat == i)).length := by
  constructor
  · rw [frame.2.1]
    refine sum_range_le_add _ _ i d (fun j other => ?_) ?_ _
    · have := windowValue_le (high := high) frame j
      have := others j other
      omega
    · have := windowValue_le (high := high) frame i
      omega
  · refine sum_map_le_count _ _ _ d (fun p => ?_) rest
    by_cases at_ : p.sourceIndex.toNat = i
    · simp only [at_, beq_self_eq_true, ↓reduceIte]
      exact here
    · simp only [beq_iff_eq, at_, ↓reduceIte, Nat.add_zero]
      exact others _ at_

/-- From PQ, the frozen raise lifts the effective balance of its target by at most its amount. -/
private theorem frozenRaise {pq : .pq ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    {state after : BeaconState preset fork}
    (computed : increaseFrozenEffectiveBalance state pq index amount = .ok after) :
    PassFrame state after ∧ after.balances = state.balances ∧
      (∀ j : Nat, j ≠ index.toNat → after.validators.data[j]? = state.validators.data[j]?) ∧
      (((after.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0 ≤
        ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0 +
          amount.toNat) := by
  unfold increaseFrozenEffectiveBalance at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  rename_i v found
  have read := getValidator_eq_ok_iff.mp found
  split at computed
  · cases computed
    exact ⟨PassFrame.refl _, rfl, fun _ _ => rfl, by omega⟩
  split at computed
  · cases computed
    exact ⟨PassFrame.refl _, rfl, fun _ _ => rfl, by omega⟩
  split at computed
  · cases computed
  rename_i sum summed
  have added := Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp summed)
  obtain ⟨inside, rfl⟩ := setValidator_ok computed
  have low : (min (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
      (getMaxEffectiveBalance preset v)).toNat ≤ v.effectiveBalance.toNat + amount.toNat := by
    have mod := Nat.mod_le amount.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have sub : (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ sum.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_mod]; omega))]
      omega
    rw [UInt64.min_def]
    split <;> rename_i le
    · omega
    · have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp le)
      omega
  generalize min (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
    (getMaxEffectiveBalance preset v) = raised at low inside ⊢
  have newRead : ∀ j, (state.putValidator index.toNat inside
      { v with effectiveBalance := raised }).validators.data[j]? =
      if index.toNat = j then some { v with effectiveBalance := raised }
      else state.validators.data[j]? := by
    intro j
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set]
  refine ⟨⟨rfl, by simp [BeaconState.putValidator], fun j => ?_,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, rfl, fun j other => ?_, ?_⟩
  · rw [newRead]
    split
    · rename_i same
      subst same
      rw [read]
      rfl
    · rfl
  · rw [newRead, ite_eq_right (Ne.symm other)]
  · rw [newRead, ite_eq_left rfl, read]
    exact low

/-- One transfer of the pass: the source pays an amount, and the target gains it.

From PQ the target also gains a frozen raise by at most that amount.

Every lift but that of the target falls, and that of the target rises by at most the amount. -/
private theorem passTransfer {a l r f : BeaconState preset fork} {src tgt : ValidatorIndex}
    {v : Validator} {b : Gwei}
    (balanceRead : a.balances.data[src.toNat]? = some b)
    (lowered : decreaseBalance a src (min b v.effectiveBalance) = .ok l)
    (raised : increaseBalance l tgt (min b v.effectiveBalance) = .ok r)
    (stepped : (if pq : .pq ≤ fork then liftAccessor (increaseFrozenEffectiveBalance r pq tgt
      (min b v.effectiveBalance)) else pure r) = .ok f) :
    PassFrame a f ∧
      (∀ j, j ≠ tgt.toNat → sourceLift f j ≤ sourceLift a j) ∧
      sourceLift f tgt.toNat ≤ sourceLift a tgt.toNat + (min b v.effectiveBalance).toNat := by
  -- The frozen raise, or nothing before PQ.
  obtain ⟨frameF, balancesF, othersF, effectiveF⟩ :
      PassFrame r f ∧ f.balances = r.balances ∧
        (∀ j : Nat, j ≠ tgt.toNat → f.validators.data[j]? = r.validators.data[j]?) ∧
        (((f.validators.data[tgt.toNat]?).map (·.effectiveBalance.toNat)).getD 0 ≤
          ((r.validators.data[tgt.toNat]?).map (·.effectiveBalance.toNat)).getD 0 +
            (min b v.effectiveBalance).toNat) := by
    split at stepped
    · exact frozenRaise (liftAccessor_ok.mp stepped)
    · cases stepped
      exact ⟨PassFrame.refl _, rfl, fun _ _ => rfl, by omega⟩
  obtain ⟨insideL, hl⟩ := decreaseBalance_eq_ok_iff.mp lowered
  obtain ⟨insideR, fits, hr⟩ := increaseBalance_eq_ok_iff.mp raised
  have stored : a.balances.data[src.toNat] = b := by
    rw [Array.getElem?_eq_getElem insideL] at balanceRead
    exact Option.some.inj balanceRead
  have validatorsL : l.validators = a.validators := by rw [hl]; rfl
  have validatorsR : r.validators = l.validators := by rw [hr]; rfl
  have balanceL : ∀ j, l.balances.data[j]? =
      if src.toNat = j then some (Uint64.saturatingSub b (min b v.effectiveBalance))
      else a.balances.data[j]? := by
    intro j
    rw [hl]
    simp only [BeaconState.putBalance, Array.getElem?_set, stored]
  have balanceR : ∀ j, r.balances.data[j]? =
      if tgt.toNat = j then some (l.balances.data[tgt.toNat] + min b v.effectiveBalance)
      else l.balances.data[j]? := by
    intro j
    rw [hr]
    simp only [BeaconState.putBalance, Array.getElem?_set]
  have frameAR : PassFrame a r := by
    have rl : PassFrame l r := by
      rw [hr]
      exact ⟨rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    have la : PassFrame a l := by
      rw [hl]
      exact ⟨rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    exact la.trans rl
  refine ⟨frameAR.trans frameF, fun j other => ?_, ?_⟩
  · unfold sourceLift
    rw [othersF j other, balancesF, validatorsR, validatorsL, balanceR,
      ite_eq_right (Ne.symm other), balanceL]
    split
    · rename_i same
      subst same
      rw [balanceRead]
      simp only [Option.map_some, Option.getD_some, Uint64.toNat_saturatingSub]
      omega
    · exact Nat.le_refl _
  · unfold sourceLift
    rw [validatorsR, validatorsL] at effectiveF
    rw [balancesF, balanceR, ite_eq_left rfl]
    simp only [Option.map_some, Option.getD_some]
    rw [Uint64.toNat_add_of_lt fits]
    have here := balanceL tgt.toNat
    rw [Array.getElem?_eq_getElem insideR] at here
    by_cases same : src.toNat = tgt.toNat
    · rw [ite_eq_left same] at here
      rw [Option.some.inj here, ← same, balanceRead]
      rw [← same] at effectiveF
      have small : (min b v.effectiveBalance).toNat ≤ b.toNat := by
        rw [UInt64.min_def]
        split
        · exact Nat.le_refl _
        · rename_i above
          exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp above))
      simp only [Uint64.toNat_saturatingSub, Option.map_some, Option.getD_some]
      omega
    · rw [ite_eq_right same] at here
      rw [← here]
      simp only [Option.map_some, Option.getD_some]
      omega

/-- A pass charges the window, the excesses and the lifts it leaves to the lifts it reads.

It adds the stake that its chained pairs can lift, from any bound on the lifts of its state. -/
private theorem passCharge (high : Nat) {nextEpoch : Epoch} :
    ∀ (L : List PendingConsolidation) (a m : BeaconState preset fork) (k : Nat)
      (lift : Nat → Nat), (∀ j, sourceLift a j ≤ lift j) →
      passPendingConsolidations nextEpoch a L = .ok (m, k) →
      PassFrame a m ∧
        ((List.range m.validators.data.size).map (windowValue high m)).sum +
            ((L.drop k).map fun p => sourceLift m p.sourceIndex.toNat).sum ≤
          ((List.range a.validators.data.size).map (windowValue high a)).sum +
            (L.map fun p => sourceLift a p.sourceIndex.toNat).sum + chainCreditFrom k L lift
  | [], a, m, k, lift, bounded, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨PassFrame.refl _, by simp⟩
  | p :: rest, a, m, k, lift, bounded, computed => by
    -- The lifts after this entry: its target may grow by the lift of its source.
    have grown : ∀ j, lift j ≤ (fun j => if j = p.targetIndex.toNat then
        lift j + lift p.sourceIndex.toNat else lift j) j := by
      intro j
      dsimp only
      split <;> omega
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source looked
    have read := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp looked)
    split at computed
    · -- A slashed source is read and dropped.
      split at computed
      · cases computed
      rename_i r recur
      cases computed
      obtain ⟨frame, bound⟩ := passCharge high rest a r.1 r.2 _
        (fun j => (bounded j).trans (grown j)) recur
      refine ⟨frame, ?_⟩
      simp only [List.drop_succ_cons, List.map_cons, List.sum_cons, chainCreditFrom]
      omega
    split at computed
    · cases computed
      exact ⟨PassFrame.refl _, by simp⟩
    split at computed
    · cases computed
    rename_i balance found
    have balanceRead := getBalance_eq_ok_iff.mp (liftAccessor_ok.mp found)
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    obtain ⟨stepped, steppedOk, r, recur, hm, hk⟩ : ∃ stepped,
        (if pq : .pq ≤ fork then liftAccessor (increaseFrozenEffectiveBalance raised pq
          p.targetIndex (min balance source.effectiveBalance)) else pure raised) =
          .ok stepped ∧ ∃ r, passPendingConsolidations nextEpoch stepped rest = .ok r ∧
          m = r.1 ∧ k = r.2 + 1 := by
      split at computed
      · rename_i pq
        split at computed
        · cases computed
        rename_i stepped steppedOk
        split at computed
        · cases computed
        rename_i r recur
        cases computed
        exact ⟨stepped, by simp only [pq, ↓reduceDIte]; exact steppedOk, r, recur, rfl, rfl⟩
      · rename_i early
        split at computed
        · cases computed
        rename_i r recur
        cases computed
        exact ⟨raised, by simp only [early, ↓reduceDIte]; rfl, r, recur, rfl, rfl⟩
    subst hm hk
    obtain ⟨frameS, others, here⟩ := passTransfer balanceRead
      (liftAccessor_ok.mp loweredOk) (liftAccessor_ok.mp raisedOk) steppedOk
    -- The source pays at most its lift.
    have paid : (min balance source.effectiveBalance).toNat ≤
        sourceLift a p.sourceIndex.toNat := by
      unfold sourceLift
      rw [read, balanceRead]
      simp only [Option.map_some, Option.getD_some]
      rw [UInt64.min_def]
      split <;> omega
    have paidLift := paid.trans (bounded p.sourceIndex.toNat)
    -- The lifts after the transfer stay within the grown bound.
    have boundedS : ∀ j, sourceLift stepped j ≤ (fun j => if j = p.targetIndex.toNat then
        lift j + lift p.sourceIndex.toNat else lift j) j := by
      intro j
      dsimp only
      split
      · rename_i at_
        subst at_
        have := bounded p.targetIndex.toNat
        omega
      · rename_i other
        exact (others j other).trans (bounded j)
    obtain ⟨frame, bound⟩ := passCharge high rest stepped r.1 r.2 _ boundedS recur
    obtain ⟨values, lifts⟩ := passValues_le (high := high) frameS others here rest
    have chained := Nat.mul_le_mul_right
      (rest.filter (·.sourceIndex.toNat == p.targetIndex.toNat)).length paidLift
    refine ⟨frameS.trans frame, ?_⟩
    simp only [List.drop_succ_cons, List.map_cons, List.sum_cons, chainCreditFrom]
    omega

/-- From Electra, the pass of the pending consolidations is a charge step, with no departure.

Each entry it reads frees the lift of its source, which pays for what its target gains.

A target that is the source of a later entry also raises the lift of that entry.

So the step credits the stake that the chained pairs of the entries it reads can lift.

The queue keeps the entries after those it reads. -/
theorem ChargeStep.processPendingConsolidations {config : Config} {budget high : Nat}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    (ok : Consensus.processPendingConsolidations s electra = .ok t) :
    ∃ read, ChargeStep config budget high s t 0
        (chainCredit s read (s.pendingConsolidations electra).data.toList) ∧
      (t.pendingConsolidations electra).data.toList =
        (s.pendingConsolidations electra).data.toList.drop read := by
  simp only [Consensus.processPendingConsolidations, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  rename_i nextEpoch next
  split at ok
  · cases ok
  rename_i passed
  cases ok
  rename_i result
  obtain ⟨m, k⟩ := result
  obtain ⟨frame, bound⟩ := passCharge high _ s m k (sourceLift s) (fun _ => le_refl _) passed
  obtain ⟨slot, -, -, queues⟩ := frame
  obtain ⟨-, earliest, left, earliestC, leftC⟩ := queues electra
  have epoch : getCurrentEpoch m = getCurrentEpoch s := by
    unfold getCurrentEpoch
    rw [slot]
  have values := windowStake_add_excesses high s
  have valuesM := windowStake_add_excesses high m
  refine ⟨k, ?_, ?_⟩
  swap
  · simp only [Array.toList_extract, List.extract_eq_take_drop]
    exact List.take_of_length_le (by simp)
  unfold ChargeStep chargePotential liftsLeft pendingLifts chainCredit
  simp only [electra, ↓reduceDIte, Array.toList_extract, List.extract_eq_take_drop]
  change windowStake m (getCurrentEpoch m).toNat high + 0 +
      (queueRoom (m.earliestExitEpoch electra).toNat (m.exitBalanceToConsume electra).toNat
          (exitChurnEnvelope config budget) ((getCurrentEpoch m).toNat + 1) high +
        queueRoom (m.earliestConsolidationEpoch electra).toNat
          (m.consolidationBalanceToConsume electra).toNat
          (consolidationChurnEnvelope config budget) ((getCurrentEpoch m).toNat + 1) high +
        (((List.take ((s.pendingConsolidations electra).data.size - k)
          ((s.pendingConsolidations electra).data.toList.drop k)).map
            fun p => sourceLift m p.sourceIndex.toNat).sum +
          ((List.range m.validators.data.size).map (excessAt m high)).sum)) ≤ _
  rw [List.take_of_length_le (by simp), earliest, left, earliestC, leftC, epoch]
  rw [epoch] at valuesM
  omega

/-- The departures of a run of charge steps are at most the stake and potential at its start.

They add its credits. -/
theorem ChargeStep.departed_le {config : Config} {budget high : Nat} {f h : Base.Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} {departed credits : Nat}
    (run : ChargeStep config budget high s t departed credits) :
    departed ≤ windowStake s (getCurrentEpoch s).toNat high +
      chargePotential config budget high s + credits := by
  unfold ChargeStep at run
  omega

/-- The churn left at the earliest open epoch of the two queues. Before Electra it is zero. -/
def queueCarry (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then
    (state.exitBalanceToConsume electra).toNat +
      (state.consolidationBalanceToConsume electra).toNat
  else 0

/-- The stake that lands in a window is at most the sum of the effective balances. -/
theorem windowStake_le_effectiveBalanceSum (low high : Nat) :
    windowStake state low high ≤ effectiveBalanceSum state :=
  sum_map_filter_le

/-- The queues of a state leave at most one churn of each per epoch through `high`, plus one. -/
theorem chargePotential_le {config : Config} {budget high : Nat}
    (ahead : (getCurrentEpoch state).toNat ≤ high) :
    chargePotential config budget high state ≤
      (high - (getCurrentEpoch state).toNat + 1) *
        (exitChurnEnvelope config budget + consolidationChurnEnvelope config budget) +
        queueCarry state + liftsLeft state high := by
  unfold chargePotential queueCarry
  split
  · have exit := queueRoom_le (state.earliestExitEpoch ‹_›).toNat
      (state.exitBalanceToConsume ‹_›).toNat (exitChurnEnvelope config budget)
      ((getCurrentEpoch state).toNat + 1) high
    have consolidation := queueRoom_le (state.earliestConsolidationEpoch ‹_›).toNat
      (state.consolidationBalanceToConsume ‹_›).toNat (consolidationChurnEnvelope config budget)
      ((getCurrentEpoch state).toNat + 1) high
    have width : high - (getCurrentEpoch state).toNat + 1 =
        high + 1 - ((getCurrentEpoch state).toNat + 1) + 1 := by omega
    rw [width, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega
  · omega

/-- The departures of a run of charge steps through `high` are bounded by its start and credits.

The bound is the effective balances at its start, and one churn of each queue per epoch.

It adds the churn left in the queues, the lifts left at its start, and its credits. -/
theorem ChargeStep.departed_le_churn {config : Config} {budget high : Nat} {f h : Base.Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} {departed credits : Nat}
    (run : ChargeStep config budget high s t departed credits)
    (ahead : (getCurrentEpoch s).toNat ≤ high) :
    departed ≤ effectiveBalanceSum s +
      (high - (getCurrentEpoch s).toNat + 1) *
        (exitChurnEnvelope config budget + consolidationChurnEnvelope config budget) +
      queueCarry s + liftsLeft s high + credits := by
  have bound := run.departed_le
  have stake := windowStake_le_effectiveBalanceSum (state := s) (getCurrentEpoch s).toNat high
  have potential := chargePotential_le (config := config) (budget := budget) ahead (state := s)
  omega

/-! ## The bound on the wave of a run

The stake that lands in a window of `n` epochs is at most one churn of each queue per epoch.

Each queue adds one churn, which an overshooting exit borrows from before the window.

An effective balance can rise after its exit is booked.

From PQ a consolidation target without a seat rises by its source.

A validator that holds a seat without attesting yet rises by hysteresis.

The pending consolidations and the balances above the effective balances bound those lifts. -/

/-- The bound on the reserve that leaves the curve over `n` epochs of a run with a budget.

The exit queue and the consolidation queue each land at most `n + 1` churns in the window.

The lifts are at most the pending consolidations at the start and those the run books.

They add the credits of the run to validators with an exit.

The stake already booked at the start is at most the effective balances at the start.

The upgrade to PQ exits each validator outside the reserve once, at most the budget. -/
def Preset.reserveWaveBound (_preset : Preset) (config : Config)
    (startEffective budget credits n : Nat) : Nat :=
  (n + 1) * (exitChurnEnvelope config budget + consolidationChurnEnvelope config budget) +
    (startEffective + (n + 1) * consolidationChurnEnvelope config budget + credits) +
    startEffective + budget


/-- The issuance of two reserves is at most the issuance of their sum, at the same rate.

Each division rounds down, so the parts lose at least what the whole loses. -/
theorem reserveIssuance_add_le_add (low high rate : Nat) :
    preset.reserveIssuance low rate + preset.reserveIssuance high rate ≤
      preset.reserveIssuance (low + high) rate := by
  unfold Preset.reserveIssuance
  have scaled := Nat.mul_le_mul_right 54 (Nat.mul_le_mul_right rate
    (Nat.div_add_div_le_add_div (x := low) (y := high)
      (z := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)))
  rw [Nat.add_mul, Nat.add_mul] at scaled
  exact (Nat.div_add_div_le_add_div (z := 64)).trans (Nat.div_le_div_right scaled)

/-- The waves of the epochs of a run are at most the wave of the reserve that leaves over it.

So a bound on the departures of a run bounds the sum of its waves at one rate. -/
theorem sum_reserveIssuance_le (rate : Nat) :
    ∀ departures : List Nat,
      (departures.map (preset.reserveIssuance · rate)).sum ≤
        preset.reserveIssuance departures.sum rate
  | [] => by simp [Preset.reserveIssuance]
  | first :: rest => by
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left (sum_reserveIssuance_le rate rest) _).trans
      (reserveIssuance_add_le_add _ _ _)

end EthLib.Consensus
