module

public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits
import EthLib.Consensus.Proofs.Transition.ActiveKept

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

/-- The lifts a state can still apply to the stake with an exit.

A pending consolidation can raise its target by its source.

A validator with an exit can raise its effective balance by hysteresis up to its balance. -/
def liftsLeft (state : BeaconState preset fork) : Nat :=
  (if electra : .pectra ≤ fork then
    ((state.pendingConsolidations electra).data.toList.map fun pending =>
      ((state.validators.data[pending.sourceIndex.toNat]?).map
        (·.effectiveBalance.toNat)).getD 0).sum
  else 0) +
  (((state.validators.data.toList.zip state.balances.data.toList).filter fun entry =>
    entry.1.activationEpoch != FAR_FUTURE_EPOCH && entry.1.exitEpoch != FAR_FUTURE_EPOCH).map
      fun entry => entry.2.toNat - entry.1.effectiveBalance.toNat).sum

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
  else 0) + liftsLeft state

/-- One step of a run charges the reserve that leaves the curve to the potential.

The stake that lands from the current epoch through `high` and the potential decrease together.

What leaves at the step is at most that decrease, plus the credits of the step.

The step's credits are what it adds to the balances of validators with an exit and to the upgrade.
-/
def ChargeStep (config : Config) (budget high : Nat) {f h : Base.Fork}
    (s : BeaconState preset f) (t : BeaconState preset h) (departed credits : Nat) : Prop :=
  windowStake t (getCurrentEpoch t).toNat high + departed + chargePotential config budget high t ≤
    windowStake s (getCurrentEpoch s).toNat high + chargePotential config budget high s + credits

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
  unfold ChargeStep chargePotential liftsLeft windowStake
  by_cases electra : Fork.pectra ≤ fork
  · obtain ⟨pending, earliest, left, earliestC, leftC⟩ := queues electra
    simp only [electra, ↓reduceDIte, validators, balances, epoch, pending, earliest, left,
      earliestC, leftC, Nat.add_zero, Nat.le_refl]
  · simp only [electra, ↓reduceDIte, validators, balances, epoch, Nat.add_zero, Nat.le_refl]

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
  have room : chargePotential config budget high t ≤ chargePotential config budget high s := by
    unfold chargePotential liftsLeft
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
    · simp only [electra, ↓reduceDIte, validators, balances, Nat.le_refl]
  omega

/-- Two charge steps make one, with the departures and the credits of both. -/
theorem ChargeStep.trans {config : Config} {budget high : Nat} {f g h : Base.Fork}
    {s : BeaconState preset f} {m : BeaconState preset g} {t : BeaconState preset h}
    {d1 d2 c1 c2 : Nat} (one : ChargeStep config budget high s m d1 c1)
    (two : ChargeStep config budget high m t d2 c2) :
    ChargeStep config budget high s t (d1 + d2) (c1 + c2) := by
  unfold ChargeStep at *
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
        queueCarry state + liftsLeft state := by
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
      queueCarry s + liftsLeft s + credits := by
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

end EthLib.Consensus
