module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Proposers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# How fast the attesting candidates fall

From PQ the proposer draws read the attesting candidates: the active validators not slashed.

A candidate stops being one only when it reaches its exit epoch or is slashed.

An exit epoch comes from the exit queue or from the consolidation queue.

Each queue releases at most its churn per epoch, plus its carry.

So along a run from a PQ state, the candidates with no exit assigned fall only so fast.

They fall at most by the slashings, the cheap departures and the queue budgets divided by `p`.

A cheap departure is one booked at a price below `p`.

The bound has no floor on the price.

An exit can be booked at an effective balance below `EJECTION_BALANCE`, even at 0.

The registry pass ejects at that balance.

But the effective balance update of the same epoch can lower it before the next pass.

So the bookings below `p` stay a term of their own.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Whether position `i` of a state holds a validator with no exit assigned. -/
def exitUnsetAt {fork : Fork} (state : BeaconState preset fork) (i : Nat) : Bool :=
  (state.validators.data[i]?.map fun v => v.exitEpoch == FAR_FUTURE_EPOCH).getD false

/-- The candidates of `epoch` at a state with no exit assigned. -/
def openCandidates {fork : Fork} (state : BeaconState preset fork) (epoch : Epoch) :
    Finset Nat :=
  (Finset.range state.validators.data.size).filter fun i =>
    isCandidateAt state epoch i = true ∧ exitUnsetAt state i = true

/-- The open candidates of `x` that are not candidates of `epoch` at `y`. -/
def droppedCandidates (x y : ForkedBeaconState preset) (epoch : Epoch) : Finset Nat :=
  (openCandidates x.state (getCurrentEpoch x.state)).filter fun i =>
    isCandidateAt y.state epoch i = false

/-- The open candidates of `x` that are not open candidates of `epoch` at `y`. -/
def closedCandidates (x y : ForkedBeaconState preset) (epoch : Epoch) : Finset Nat :=
  (openCandidates x.state (getCurrentEpoch x.state)).filter fun i =>
    i ∉ openCandidates y.state epoch

/-- The candidates of `x` that are slashed at `y`. -/
def slashedCandidates (x y : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range x.state.validators.data.size).filter fun i =>
    isCandidateAt x.state (getCurrentEpoch x.state) i = true ∧
      slashedFlagAt y.state i = some true

/-- The budget of one departure queue through epoch `high`: its carry and `cap` per epoch.

The queue is open from `earliest`, with `available` left there. -/
def queueBudget (earliest available : Nat) (high cap : Nat) : Nat :=
  if earliest ≤ high then available + (high - earliest) * cap else 0

/-- The departures of a run by epoch `high` booked at a price below `p`. -/
def cheapDepartures {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high p : Nat) : Nat :=
  (tail.departureCharges.filter fun c => c.epoch ≤ high ∧ c.amount < p).length

/-- An open candidate of `x` keeps its activation and stays active through the current epoch.

At `y` it holds a validator activated by the current epoch of `x` that exits after it. -/
private theorem open_kept {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (pq : .pq ≤ x.fork) {i : Nat} (member : i ∈ openCandidates x.state (getCurrentEpoch x.state)) :
    ∃ v w, x.state.validators.data[i]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      v.slashed = false ∧ y.state.validators.data[i]? = some w ∧
      w.activationEpoch ≤ getCurrentEpoch x.state ∧ getCurrentEpoch x.state < w.exitEpoch := by
  simp only [openCandidates, Finset.mem_filter, Finset.mem_range] at member
  obtain ⟨inside, candidate, unset⟩ := member
  obtain ⟨v, found⟩ : ∃ v, x.state.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  simp only [isCandidateAt, slashedFlagAt, found, Option.map_some, Option.getD_some,
    Bool.and_eq_true, Bool.not_eq_true'] at candidate
  simp only [exitUnsetAt, found, Option.map_some, Option.getD_some, beq_iff_eq] at unset
  have stays := activeKept_of_chainSteps_of_pq tail.chainSteps (Nat.le_trans (by decide) pq)
    (getCurrentEpoch x.state)
    (getCurrentEpoch_le_activityFixedEpoch _) i
  rw [candidate.1] at stays
  obtain ⟨w, foundY, activeY⟩ := isActiveAt_eq_true_iff.mp stays
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeY
  exact ⟨v, w, found, unset, candidate.2, foundY, activeY.1, activeY.2⟩

/-- An open candidate of `x` whose exit `y` assigns has a charge at that exit epoch.

The exit lies after the current epoch of `x`, which is at least the Izar fork epoch. -/
private theorem open_charge {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (pq : .pq ≤ x.fork) (upgraded : config.IZAR_FORK_EPOCH ≤ getCurrentEpoch x.state) {i : Nat}
    (member : i ∈ openCandidates x.state (getCurrentEpoch x.state)) {w : Validator}
    (foundY : y.state.validators.data[i]? = some w) (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ charge ∈ tail.departureCharges, charge.index = i ∧ charge.epoch = w.exitEpoch.toNat ∧
      (getCurrentEpoch x.state).toNat < charge.epoch := by
  obtain ⟨v, w', found, unset, -, foundY', -, after⟩ := open_kept tail pq member
  obtain rfl : w' = w := Option.some.inj (foundY'.symm.trans foundY)
  obtain ⟨charge, chargeMember, index, epoch⟩ :=
    departure_charge_of_assigned_lowered (config := config) tail i v w' found foundY unset assigned
  rcases epoch with epoch | ⟨-, fork⟩
  · exact ⟨charge, chargeMember, index, epoch, epoch ▸ UInt64.lt_iff_toNat_lt.mp after⟩
  · rw [fork] at after
    exact absurd (UInt64.lt_of_lt_of_le after upgraded) (UInt64.lt_irrefl _)

/-- A sum over the distinct elements of a list is at most the sum over the list. -/
private theorem sum_toFinset_le {α : Type} [DecidableEq α] (l : List α) (f : α → Nat) :
    ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases present : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem present]
      omega
    · rw [Finset.sum_insert present]
      omega

/-- A queue trace with every rate at most `cap` releases at most `queueBudget` through `high`. -/
private theorem trace_le_queueBudget {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) (high cap : Nat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) :
    ((calls.filter fun call => call.epoch.toNat ≤ high).map (·.amount.toNat)).sum ≤
      queueBudget earliest.toNat available.toNat high cap := by
  have bound := trace_window_envelope_from trace (fun _ => cap) 0 high (fun _ _ => Nat.zero_le _)
    (fun call member _ _ _ _ => rates call member)
  rw [queueBudget]
  by_cases opened : earliest.toNat ≤ high
  · simp only [opened, ↓reduceIte, Finset.sum_const_nat (fun _ _ => rfl), Nat.card_Ico,
      Nat.max_eq_right (Nat.zero_le _)] at bound ⊢
    have : high + 1 - (earliest.toNat + 1) = high - earliest.toNat := by omega
    rwa [this] at bound
  · simpa only [opened, ↓reduceIte] using bound

/-- Every call of a queue trace completes by the epoch where the trace ends. -/
private theorem trace_epoch_le_end {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) :
    ∀ call ∈ calls, call.epoch.toNat ≤ epoch.toNat := by
  induction trace with
  | nil => simp
  | cons call rest ih =>
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · exact rest.start_le_end
    · exact ih c later

/-- Validators of `D` each slashed or charged after `x` by `high` fit the bound.

The bound is the slashings, the cheap departures and the queue budgets divided by `p`. -/
private theorem card_le_of_charged {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The state `x` is at PQ or later, and its epoch is not before the Izar fork epoch.
    (pq : .pq ≤ x.fork) (upgraded : config.IZAR_FORK_EPOCH ≤ getCurrentEpoch x.state)
    -- The price `p` is positive.
    (D : Finset Nat) (high p : Nat) (positive : 0 < p) (cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, each step of the run starts with a consolidation churn of at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap)
    -- Each position of `D` slashed at `y` is a slashed candidate.
    (slashed : ∀ i ∈ D, slashedFlagAt y.state i = some true → i ∈ slashedCandidates x y)
    -- Each other position of `D` has a charge, past the epoch of `x` and at most `high`.
    (charged : ∀ i ∈ D, slashedFlagAt y.state i ≠ some true →
      ∃ charge ∈ tail.departureCharges, charge.index = i ∧
        (getCurrentEpoch x.state).toNat < charge.epoch ∧ charge.epoch ≤ high) :
    -- The state `x` is at Electra or later, since it is at PQ or later.
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    -- The size of `D` is at most the slashed candidates, the cheap departures and a quotient.
    D.card ≤ (slashedCandidates x y).card + cheapDepartures tail high p +
      -- The quotient is over `p`, and counts the budget of the exit queue.
      (queueBudget (x.state.earliestExitEpoch ex).toNat (x.state.exitBalanceToConsume ex).toNat
          high exitCap +
        -- It also counts the budget of the consolidation queue.
        queueBudget (x.state.earliestConsolidationEpoch ex).toNat
          (x.state.consolidationBalanceToConsume ex).toNat high cap) / p := by
  intro ex
  classical
  obtain ⟨exits, after, consolidations, covered, exitCases, consolidationTrace, exitCalls,
      consolidationCalls⟩ :=
    Run.departureCallTraces_seatsLowered tail ex cap exitCap indexable exitRates rates
  obtain ⟨-, rfl, exitTrace⟩ := exitCases.resolve_right fun ⟨early, _⟩ =>
    absurd (Nat.lt_of_lt_of_le early (Nat.le_trans (by decide) pq)) (Nat.lt_irrefl _)
  set calls := exits ++ consolidations
  set R := D.filter fun i => slashedFlagAt y.state i ≠ some true
  -- Each validator of `R` has its charge and the queue call behind it.
  have pick : ∀ i ∈ R, ∃ pair : DepartureCharge × IndexedDepartureCall preset config,
      pair.1 ∈ tail.departureCharges ∧ pair.1.index = i ∧ pair.1.epoch ≤ high ∧
      pair.2 ∈ calls ∧ pair.2.index = some i ∧ pair.2.call.epoch.toNat ≤ high ∧
      pair.2.call.amount.toNat = pair.1.amount := by
    intro i member
    obtain ⟨inD, kept⟩ := Finset.mem_filter.mp member
    obtain ⟨charge, chargeMember, index, afterX, byHigh⟩ := charged i inD kept
    rcases covered charge chargeMember with ⟨called, present, calledIndex, epoch, amount⟩ |
        ⟨-, fork⟩
    · refine ⟨(charge, called), chargeMember, index, byHigh, ?_, index ▸ calledIndex,
        epoch ▸ byHigh, amount⟩
      simpa [calls] using present
    · have := UInt64.le_iff_toNat_le.mp upgraded
      omega
  choose pair facts using pick
  -- The validators of `D` split into the slashed, the cheap and the others.
  have splitD : D.card =
      (D.filter fun i => ¬ slashedFlagAt y.state i ≠ some true).card + R.card :=
    (Finset.card_filter_add_card_filter_not _).symm.trans (Nat.add_comm _ _)
  have slashedLe : (D.filter fun i => ¬ slashedFlagAt y.state i ≠ some true).card ≤
      (slashedCandidates x y).card := by
    apply Finset.card_le_card
    intro i member
    obtain ⟨inD, flagged⟩ := Finset.mem_filter.mp member
    exact slashed i inD (not_not.mp flagged)
  set C := R.attach.filter fun a => (pair a.1 a.2).1.amount < p
  set E := R.attach.filter fun a => ¬ (pair a.1 a.2).1.amount < p
  have splitR : R.card = C.card + E.card := by
    rw [← Finset.card_attach (s := R)]
    exact (Finset.card_filter_add_card_filter_not _).symm
  -- The cheap ones have distinct charges of the run, by their indices.
  have cheapLe : C.card ≤ cheapDepartures tail high p := by
    refine Nat.le_trans ?_ (List.toFinset_card_le _)
    refine Finset.card_le_card_of_injOn (fun a => (pair a.1 a.2).1) ?_ ?_
    · intro a member
      have below := (Finset.mem_filter.mp member).2
      obtain ⟨chargeMember, -, byHigh, -⟩ := facts a.1 a.2
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨chargeMember, byHigh, below⟩
    · intro a _ b _ same
      have one := (facts a.1 a.2).2.1
      have two := (facts b.1 b.2).2.1
      exact Subtype.ext (one.symm.trans ((congrArg DepartureCharge.index same).trans two))
  -- The others each spend at least `p` of a queue, on distinct calls.
  have dearLe : E.card * p ≤
      queueBudget (x.state.earliestExitEpoch ex).toNat (x.state.exitBalanceToConsume ex).toNat
          high exitCap +
        queueBudget (x.state.earliestConsolidationEpoch ex).toNat
          (x.state.consolidationBalanceToConsume ex).toNat high cap := by
    have injective : Set.InjOn (fun a : R => (pair a.1 a.2).2) E := by
      intro a _ b _ same
      have one := (facts a.1 a.2).2.2.2.2.1
      have two := (facts b.1 b.2).2.2.2.2.1
      exact Subtype.ext (Option.some.inj
        (one.symm.trans ((congrArg IndexedDepartureCall.index same).trans two)))
    calc E.card * p = ∑ _a ∈ E, p := (Finset.sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ a ∈ E, (pair a.1 a.2).2.call.amount.toNat := by
          apply Finset.sum_le_sum
          intro a member
          have above := (Finset.mem_filter.mp member).2
          rw [(facts a.1 a.2).2.2.2.2.2.2]
          omega
      _ = ∑ b ∈ E.image (fun a => (pair a.1 a.2).2), b.call.amount.toNat :=
          (Finset.sum_image (f := fun b => b.call.amount.toNat) injective).symm
      _ ≤ ∑ b ∈ (calls.filter fun c => c.call.epoch.toNat ≤ high).toFinset,
            b.call.amount.toNat := by
          apply Finset.sum_le_sum_of_subset
          intro b member
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp member
          obtain ⟨-, -, -, present, -, byHigh, -⟩ := facts a.1 a.2
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨present, byHigh⟩
      _ ≤ ((calls.filter fun c => c.call.epoch.toNat ≤ high).map
            fun c => c.call.amount.toNat).sum := sum_toFinset_le _ _
      _ ≤ _ := by
          have exitBound := trace_le_queueBudget exitTrace high exitCap (by
            intro call member
            obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
            exact exitCalls called (by simpa using present))
          have consolidationBound := trace_le_queueBudget consolidationTrace high cap (by
            intro call member
            obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
            exact consolidationCalls called present)
          simp only [List.filter_map, List.map_map] at exitBound consolidationBound
          simp only [calls, List.filter_append, List.map_append, List.sum_append]
          exact Nat.add_le_add exitBound consolidationBound
  have dearDiv : E.card ≤ _ / p := (Nat.le_div_iff_mul_le positive).mpr dearLe
  omega

/-- A validator of `D` slashed at `y` that was a candidate of `x` is a slashed candidate. -/
private theorem slashed_of_open {x y : ForkedBeaconState preset} {epoch : Epoch} {i : Nat}
    (member : i ∈ openCandidates x.state epoch) (current : epoch = getCurrentEpoch x.state)
    (flagged : slashedFlagAt y.state i = some true) : i ∈ slashedCandidates x y := by
  subst current
  simp only [openCandidates, slashedCandidates, Finset.mem_filter] at member ⊢
  exact ⟨member.1, member.2.1, flagged⟩

/-- **Along a run from PQ, the candidates fall only as fast as the queues and slashings allow.**

Take a run from a PQ state `x`, whose current epoch is at least the Izar fork epoch, to `y`.

Count the candidates of `x` with no exit assigned that are not candidates of `high` at `y`.

There are at most as many as these terms:

- the candidates of `x` that are slashed at `y`;
- the departures of the run by `high` booked at a price below `p`;
- the two queue budgets through `high`, divided by `p`.

A departure's price is the validator's effective balance where its exit is booked.

A queue budget is its carry at `x` and its churn cap for each epoch from its open epoch at `x`.

So each budget counts `high - earliest(x)` epochs, where `earliest(x)` is the queue's stored epoch.

A stored epoch can lie far before the current epoch of `x`, and then the budget counts those epochs.

`Run.candidates_decay_elapsed` counts from the current epoch, given both stored epochs reach it.

`exitCap` and `cap` bound the exit and the consolidation churn where each step starts. -/
theorem Run.candidates_decay {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The state `x` is at PQ or later, and its epoch is not before the Izar fork epoch.
    (pq : .pq ≤ x.fork) (upgraded : config.IZAR_FORK_EPOCH ≤ getCurrentEpoch x.state)
    -- The epoch `high` is not before that of `x`, and is not the far future epoch.
    (high : Epoch) (late : getCurrentEpoch x.state ≤ high) (finite : high < FAR_FUTURE_EPOCH)
    -- The price `p` is positive.
    (p : Nat) (positive : 0 < p) (cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, each step of the run starts with a consolidation churn of at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- The state `x` is at Electra or later, since it is at PQ or later.
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    -- The dropped candidates are at most the slashed ones plus the two terms below.
    (droppedCandidates x y high).card ≤ (slashedCandidates x y).card +
      -- The first term is the cheap departures.
      cheapDepartures tail high.toNat p +
      -- The second term is over `p`, and counts the budget of the exit queue.
      (queueBudget (x.state.earliestExitEpoch ex).toNat (x.state.exitBalanceToConsume ex).toNat
          high.toNat exitCap +
        -- It also counts the budget of the consolidation queue.
        queueBudget (x.state.earliestConsolidationEpoch ex).toNat
          (x.state.consolidationBalanceToConsume ex).toNat high.toNat cap) / p := by
  apply card_le_of_charged tail pq upgraded _ high.toNat p positive cap exitCap indexable
    exitRates rates
  · intro i member flagged
    exact slashed_of_open (Finset.mem_filter.mp member).1 rfl flagged
  · intro i member kept
    obtain ⟨isOpen, gone⟩ := Finset.mem_filter.mp member
    obtain ⟨-, w, -, -, -, foundY, activated, after⟩ := open_kept tail pq isOpen
    have unslashed : w.slashed = false := by
      simp only [slashedFlagAt, foundY, Option.map_some] at kept
      simpa using kept
    simp only [isCandidateAt, isActiveAt, slashedFlagAt, foundY, Option.map_some,
      Option.getD_some, unslashed, Bool.not_false, Bool.and_true, isActiveValidator,
      Bool.and_eq_false_imp, decide_eq_true_eq] at gone
    have exitLe : w.exitEpoch ≤ high := by
      simpa [UInt64.not_lt] using gone (UInt64.le_trans activated late)
    have assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro far
      rw [far] at exitLe
      exact absurd (UInt64.lt_of_lt_of_le finite exitLe) (UInt64.lt_irrefl _)
    obtain ⟨charge, chargeMember, index, epoch, afterX⟩ :=
      open_charge tail pq upgraded isOpen foundY assigned
    exact ⟨charge, chargeMember, index, afterX, epoch ▸ UInt64.le_iff_toNat_le.mp exitLe⟩

/-- A queue opened no earlier than `current` holds its carry and a cap per epoch from `current`. -/
theorem queueBudget_le_elapsed {earliest available high cap current : Nat}
    (opened : current ≤ earliest) :
    queueBudget earliest available high cap ≤ available + (high - current) * cap := by
  unfold queueBudget
  split
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · exact Nat.zero_le _

/-- **The candidate decay over the epochs elapsed from `x`.**

Assume both stored queue epochs of `x` are at least its current epoch.

Then the queue term of `Run.candidates_decay` is at most both carries and both caps per epoch.

The epochs run from the current epoch of `x` to `high`. -/
theorem Run.candidates_decay_elapsed {x y : ForkedBeaconState preset}
    -- The run starts at `x`, at PQ or later.
    (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    -- The epoch of `x` is not before the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH ≤ getCurrentEpoch x.state)
    -- The epoch `high` is not before that of `x`, and is not the far future epoch.
    (high : Epoch) (late : getCurrentEpoch x.state ≤ high) (finite : high < FAR_FUTURE_EPOCH)
    -- The price `p` is positive.
    (p : Nat) (positive : 0 < p) (cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, each step of the run starts with a consolidation churn of at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- The state `x` is at Electra or later, since it is at PQ or later.
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    -- The earliest exit epoch of `x` is not before its current epoch.
    getCurrentEpoch x.state ≤ x.state.earliestExitEpoch ex →
    -- Neither is its earliest consolidation epoch.
    getCurrentEpoch x.state ≤ x.state.earliestConsolidationEpoch ex →
    -- The dropped candidates are at most the slashed ones plus the two terms below.
    (droppedCandidates x y high).card ≤ (slashedCandidates x y).card +
      -- The first term is the cheap departures.
      cheapDepartures tail high.toNat p +
      -- The second term is over `p`, and counts the balances left in the two queues.
      ((x.state.exitBalanceToConsume ex).toNat + (x.state.consolidationBalanceToConsume ex).toNat +
        -- It also counts both caps for each epoch from that of `x` to `high`.
        (high.toNat - (getCurrentEpoch x.state).toNat) * (exitCap + cap)) / p := by
  intro ex exitOpen consolidationOpen
  have bound : (droppedCandidates x y high).card ≤ (slashedCandidates x y).card +
      cheapDepartures tail high.toNat p +
      (queueBudget (x.state.earliestExitEpoch ex).toNat (x.state.exitBalanceToConsume ex).toNat
          high.toNat exitCap +
        queueBudget (x.state.earliestConsolidationEpoch ex).toNat
          (x.state.consolidationBalanceToConsume ex).toNat high.toNat cap) / p :=
    Run.candidates_decay tail pq upgraded high late finite p positive cap exitCap indexable
      exitRates rates
  have exitLe := queueBudget_le_elapsed (available := (x.state.exitBalanceToConsume ex).toNat)
    (high := high.toNat) (cap := exitCap) (UInt64.le_iff_toNat_le.mp exitOpen)
  have consolidationLe := queueBudget_le_elapsed
    (available := (x.state.consolidationBalanceToConsume ex).toNat) (high := high.toNat)
    (cap := cap) (UInt64.le_iff_toNat_le.mp consolidationOpen)
  refine bound.trans (Nat.add_le_add_left (Nat.div_le_div_right ?_) _)
  rw [Nat.mul_add]
  omega

/-- **Within the lookahead, only slashings remove the open candidates.**

An exit booked at `x` or later takes effect only after `MAX_SEED_LOOKAHEAD` epochs.

So up to that epoch every candidate of `x` with no exit assigned stays one unless slashed. -/
theorem Run.candidates_kept_lookahead {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (high : Epoch)
    (late : getCurrentEpoch x.state ≤ high) (finite : high < FAR_FUTURE_EPOCH)
    (soon : high ≤ activityFixedEpoch x.state) :
    droppedCandidates x y high ⊆ slashedCandidates x y := by
  intro i member
  obtain ⟨isOpen, gone⟩ := Finset.mem_filter.mp member
  obtain ⟨v, w, found, unset, -, foundY, -, -⟩ := open_kept tail pq isOpen
  have candidate := (Finset.mem_filter.mp isOpen).2.1
  simp only [isCandidateAt, isActiveAt, slashedFlagAt, found, Option.map_some,
    Option.getD_some, Bool.and_eq_true, isActiveValidator, decide_eq_true_eq] at candidate
  -- At `x` the validator is active through `high`, so it is at `y` too.
  have activeX : isActiveAt x.state high i = true := by
    refine isActiveAt_eq_true_iff.mpr ⟨v, found, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, unset]
    exact ⟨UInt64.le_trans candidate.1.1 late, finite⟩
  have stays :=
    activeKept_of_chainSteps_of_pq tail.chainSteps (Nat.le_trans (by decide) pq) high soon i
  rw [activeX] at stays
  -- So it is no longer a candidate only because it is slashed.
  have flagged : slashedFlagAt y.state i = some true := by
    simp only [isCandidateAt, stays, Bool.true_and, Bool.not_eq_false'] at gone
    simp only [slashedFlagAt, foundY, Option.map_some, Option.getD_some] at gone ⊢
    rw [gone]
  exact slashed_of_open isOpen rfl flagged

/-- **Along a run from PQ, exits booked and slashings bound how many open candidates close.**

Take a run from a PQ state `x`, whose current epoch is at least the Izar fork epoch, to `y`.

Count the open candidates of `x` that are not open candidates of `epoch` at `y`.

An open candidate is a candidate with no exit assigned.

The bound of `Run.candidates_decay` holds for them through `high`.

That is the later of the two queue epochs at `y`.

Every exit booked in the run completes by then. -/
theorem Run.openCandidates_decay {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The state `x` is at PQ or later, and its epoch is not before the Izar fork epoch.
    (pq : .pq ≤ x.fork) (upgraded : config.IZAR_FORK_EPOCH ≤ getCurrentEpoch x.state)
    -- The epoch `epoch` is not before that of `x`, and is not the far future epoch.
    (epoch : Epoch) (late : getCurrentEpoch x.state ≤ epoch) (finite : epoch < FAR_FUTURE_EPOCH)
    -- The price `p` is positive.
    (p : Nat) (positive : 0 < p) (cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, each step of the run starts with a consolidation churn of at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- The state `x` is at Electra or later, since it is at PQ or later.
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    -- So is the state `y`, since a fork never goes back.
    let ey : .pectra ≤ y.fork := Nat.le_trans ex (fork_le_of_chainSteps tail.chainSteps)
    -- The bound `high` is the later of the earliest exit and consolidation epochs of `y`.
    let high :=
      max (y.state.earliestExitEpoch ey).toNat (y.state.earliestConsolidationEpoch ey).toNat
    -- The closed candidates are at most the slashed ones plus the two terms below.
    (closedCandidates x y epoch).card ≤ (slashedCandidates x y).card +
      -- The first term is the cheap departures.
      cheapDepartures tail high p +
      -- The second term is over `p`, and counts the budget of the exit queue.
      (queueBudget (x.state.earliestExitEpoch ex).toNat (x.state.exitBalanceToConsume ex).toNat
          high exitCap +
        -- It also counts the budget of the consolidation queue.
        queueBudget (x.state.earliestConsolidationEpoch ex).toNat
          (x.state.consolidationBalanceToConsume ex).toNat high cap) / p := by
  intro ex ey high
  obtain ⟨exits, after, consolidations, covered, exitCases, consolidationTrace, -, -⟩ :=
    Run.departureCallTraces_seatsLowered tail ex cap exitCap indexable exitRates rates
  obtain ⟨-, rfl, exitTrace⟩ := exitCases.resolve_right fun ⟨early, _⟩ =>
    absurd (Nat.lt_of_lt_of_le early (Nat.le_trans (by decide) pq)) (Nat.lt_irrefl _)
  apply card_le_of_charged tail pq upgraded _ high p positive cap exitCap indexable
    exitRates rates
  · intro i member flagged
    exact slashed_of_open (Finset.mem_filter.mp member).1 rfl flagged
  · intro i member kept
    obtain ⟨isOpen, closed⟩ := Finset.mem_filter.mp member
    obtain ⟨-, w, -, -, -, foundY, activated, -⟩ := open_kept tail pq isOpen
    have unslashed : w.slashed = false := by
      simp only [slashedFlagAt, foundY, Option.map_some] at kept
      simpa using kept
    -- An unslashed validator with no exit assigned would still be an open candidate.
    have assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro far
      apply closed
      simp only [openCandidates, Finset.mem_filter, Finset.mem_range]
      refine ⟨(Array.getElem?_eq_some_iff.mp foundY).1, ?_, ?_⟩
      · simp only [isCandidateAt, isActiveAt, slashedFlagAt, foundY, Option.map_some,
          Option.getD_some, unslashed, Bool.not_false, Bool.and_true, isActiveValidator,
          Bool.and_eq_true, decide_eq_true_eq, far]
        exact ⟨UInt64.le_trans activated late, finite⟩
      · simp [exitUnsetAt, foundY, far]
    obtain ⟨charge, chargeMember, index, -, afterX⟩ :=
      open_charge tail pq upgraded isOpen foundY assigned
    refine ⟨charge, chargeMember, index, afterX, ?_⟩
    -- The charge's call completes by the end epoch of its queue's trace.
    rcases covered charge chargeMember with ⟨called, present, -, epoch, -⟩ | ⟨-, fork⟩
    · rw [← epoch]
      rcases List.mem_append.mp present with present | present
      · exact Nat.le_trans (trace_epoch_le_end exitTrace _
          (List.mem_map_of_mem (by simpa using present))) (Nat.le_max_left _ _)
      · exact Nat.le_trans (trace_epoch_le_end consolidationTrace _
          (List.mem_map_of_mem present)) (Nat.le_max_right _ _)
    · have := UInt64.le_iff_toNat_le.mp upgraded
      omega

/-- The open candidates of `x` still candidates of `epoch` at `y` are proposer candidates. -/
private theorem kept_le_size {x y : ForkedBeaconState preset} (pqY : .pq ≤ y.fork)
    (fits : y.state.RegistryIndexable) (grows : x.state.validators.data.size ≤
      y.state.validators.data.size) (epoch : Epoch) {candidates : Array ValidatorIndex}
    (computed : pqProposerCandidates y.state pqY epoch = .ok candidates) :
    ((openCandidates x.state (getCurrentEpoch x.state)).filter fun i =>
      ¬ isCandidateAt y.state epoch i = false).card ≤ candidates.size := by
  classical
  rw [← Array.length_toList]
  refine Nat.le_trans ?_ (List.toFinset_card_le _)
  refine Finset.card_le_card_of_injOn (fun i => i.toUInt64) ?_ ?_
  · intro i member
    obtain ⟨isOpen, candidate⟩ := Finset.mem_filter.mp member
    have inside := Nat.lt_of_lt_of_le
      (Finset.mem_range.mp (Finset.mem_filter.mp isOpen).1) grows
    have found := Array.getElem?_eq_getElem inside
    simp only [Bool.not_eq_false, isCandidateAt, isActiveAt, slashedFlagAt, found,
      Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at candidate
    simp only [Finset.mem_coe, List.mem_toFinset, Array.mem_toList_iff]
    exact mem_pqProposerCandidates pqY computed found candidate.1 candidate.2
  · intro i one j two same
    have small (k : Nat) (member : k ∈ ((openCandidates x.state (getCurrentEpoch x.state)).filter
        fun i => ¬ isCandidateAt y.state epoch i = false)) : k < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1) grows) fits
    have := congrArg UInt64.toNat same
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (small i one),
      UInt64.toNat_ofNat_of_lt' (small j two)] at this
    exact this

/-- **The proposer draws of an epoch fill while the open candidates outlast the decay bound.**

Let `x` have at least `SLOTS_PER_EPOCH` open candidates more than `Run.candidates_decay` bounds.

Then the candidates of `high` at `y` fill the slots. -/
theorem Run.candidatesFill_of_decay {x y : ForkedBeaconState preset}
    -- The run starts at `x`, at PQ or later.
    (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    -- The epoch of `x` is not before the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH ≤ getCurrentEpoch x.state)
    -- The epoch `high` is not before that of `x`, and is not the far future epoch.
    (high : Epoch) (late : getCurrentEpoch x.state ≤ high) (finite : high < FAR_FUTURE_EPOCH)
    -- The price `p` is positive.
    (p : Nat) (positive : 0 < p) (cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- The registry positions of `y` fit 64 bits too.
    (fits : y.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, each step of the run starts with a consolidation churn of at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- The state `x` is at Electra or later, since it is at PQ or later.
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    -- The slots of an epoch, plus the bound on the lost candidates, are at most the open ones.
    preset.SLOTS_PER_EPOCH.toNat + (slashedCandidates x y).card +
        cheapDepartures tail high.toNat p +
        (queueBudget (x.state.earliestExitEpoch ex).toNat (x.state.exitBalanceToConsume ex).toNat
            high.toNat exitCap +
          queueBudget (x.state.earliestConsolidationEpoch ex).toNat
            (x.state.consolidationBalanceToConsume ex).toNat high.toNat cap) / p ≤
        (openCandidates x.state (getCurrentEpoch x.state)).card →
      -- Then the candidates of `high` at `y` fill the slots.
      CandidatesFill y.state high := by
  intro ex enough pqY candidates computed
  have bound := Run.candidates_decay tail pq upgraded high late finite p positive cap exitCap
    indexable exitRates rates
  dsimp only at bound
  have kept := kept_le_size pqY fits (registryGrows_of_chainSteps tail.chainSteps) high computed
  have split := Finset.card_filter_add_card_filter_not
    (s := openCandidates x.state (getCurrentEpoch x.state))
    (p := fun i => isCandidateAt y.state high i = false)
  simp only [droppedCandidates] at bound
  omega

/-- **While the open candidates outlast the core and the decay bound, one waits outside the core.**

Let `x` have more than `CORE_SIZE` open candidates beyond what `Run.openCandidates_decay` bounds.

Then any core of at most `CORE_SIZE` misses an open candidate of `epoch` at `y`.

The core admits only such candidates. -/
theorem Run.coreEntrant_of_decay {x y : ForkedBeaconState preset}
    -- The run starts at `x`, at PQ or later.
    (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    -- The epoch of `x` is not before the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH ≤ getCurrentEpoch x.state)
    -- The epoch `epoch` is not before that of `x`, and is not the far future epoch.
    (epoch : Epoch) (late : getCurrentEpoch x.state ≤ epoch) (finite : epoch < FAR_FUTURE_EPOCH)
    -- The price `p` is positive.
    (p : Nat) (positive : 0 < p) (cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, each step of the run starts with a consolidation churn of at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap)
    -- The list `core` has at most `CORE_SIZE` members.
    (core : List ValidatorIndex) (seats : core.length ≤ config.CORE_SIZE.toNat) :
    -- The state `x` is at Electra or later, since it is at PQ or later.
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    -- So is the state `y`, since a fork never goes back.
    let ey : .pectra ≤ y.fork := Nat.le_trans ex (fork_le_of_chainSteps tail.chainSteps)
    -- The bound `high` is the later of the earliest exit and consolidation epochs of `y`.
    let high :=
      max (y.state.earliestExitEpoch ey).toNat (y.state.earliestConsolidationEpoch ey).toNat
    -- The core size, plus the bound on the lost candidates, is below the count of open ones.
    config.CORE_SIZE.toNat + (slashedCandidates x y).card + cheapDepartures tail high p +
        (queueBudget (x.state.earliestExitEpoch ex).toNat (x.state.exitBalanceToConsume ex).toNat
            high exitCap +
          queueBudget (x.state.earliestConsolidationEpoch ex).toNat
            (x.state.consolidationBalanceToConsume ex).toNat high cap) / p <
        (openCandidates x.state (getCurrentEpoch x.state)).card →
      -- Then some open candidate of `epoch` at `y` is not in the core.
      ∃ i ∈ openCandidates y.state epoch, ∀ j ∈ core, j.toNat ≠ i := by
  intro ex ey high enough
  classical
  have bound : (closedCandidates x y epoch).card ≤ (slashedCandidates x y).card +
      cheapDepartures tail high p +
      (queueBudget (x.state.earliestExitEpoch ex).toNat (x.state.exitBalanceToConsume ex).toNat
          high exitCap +
        queueBudget (x.state.earliestConsolidationEpoch ex).toNat
          (x.state.consolidationBalanceToConsume ex).toNat high cap) / p :=
    Run.openCandidates_decay tail pq upgraded epoch late finite p positive cap exitCap
      indexable exitRates rates
  have split := Finset.card_filter_add_card_filter_not
    (s := openCandidates x.state (getCurrentEpoch x.state))
    (p := fun i => i ∉ openCandidates y.state epoch)
  have stays : ((openCandidates x.state (getCurrentEpoch x.state)).filter fun i =>
      ¬ i ∉ openCandidates y.state epoch).card ≤ (openCandidates y.state epoch).card :=
    Finset.card_le_card fun i member => not_not.mp (Finset.mem_filter.mp member).2
  have coreCard : (core.map (·.toNat)).toFinset.card ≤ config.CORE_SIZE.toNat :=
    (List.toFinset_card_le _).trans (by simpa using seats)
  simp only [closedCandidates] at bound
  obtain ⟨i, member, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (core.map (·.toNat)).toFinset) (t := openCandidates y.state epoch) (by omega)
  refine ⟨i, member, fun j inCore same => outside ?_⟩
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨j, inCore, same⟩

end EthLib.Consensus.DirectSafety
