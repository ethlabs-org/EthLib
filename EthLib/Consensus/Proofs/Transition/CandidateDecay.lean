module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Accessors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# How fast the attesting candidates fall

From PQ the proposer draws read the attesting candidates: the active validators that are not slashed.

A candidate stops being one only when it reaches its exit epoch or is slashed.

An exit epoch comes from the exit queue or the consolidation queue.

Each queue releases at most its churn per epoch, plus its carry.

So along a run from a PQ state, the candidates with no exit assigned fall at most by the slashings,
the departures booked below a price `p`, and the queue budgets divided by `p`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Whether position `i` of a state holds an attesting candidate of `epoch`.

That is a validator active in `epoch` and not slashed, as `get_attesting_candidates` reads. -/
def candidateAt {fork : Fork} (state : BeaconState preset fork) (epoch : Epoch) (i : Nat) :
    Bool :=
  (state.validators.data[i]?.map fun v => isActiveValidator v epoch && !v.slashed).getD false

/-- Whether position `i` of a state holds a validator with no exit assigned. -/
def exitUnsetAt {fork : Fork} (state : BeaconState preset fork) (i : Nat) : Bool :=
  (state.validators.data[i]?.map fun v => v.exitEpoch == FAR_FUTURE_EPOCH).getD false

/-- Whether position `i` of a state holds a slashed validator. -/
def slashedAt {fork : Fork} (state : BeaconState preset fork) (i : Nat) : Bool :=
  (state.validators.data[i]?.map (·.slashed)).getD false

/-- The candidates of `x` with no exit assigned that are not candidates of `epoch` at `y`. -/
def droppedCandidates (x y : ForkedBeaconState preset) (epoch : Epoch) : Finset Nat :=
  (Finset.range x.state.validators.data.size).filter fun i =>
    candidateAt x.state (getCurrentEpoch x.state) i = true ∧ exitUnsetAt x.state i = true ∧
      candidateAt y.state epoch i = false

/-- The candidates of `x` that are slashed at `y`. -/
def slashedCandidates (x y : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range x.state.validators.data.size).filter fun i =>
    candidateAt x.state (getCurrentEpoch x.state) i = true ∧ slashedAt y.state i = true

/-- The budget of one departure queue through epoch `high`: its carry and `cap` per epoch.

The queue is open from `earliest`, with `available` left there. -/
def queueBudget (earliest available : Nat) (high cap : Nat) : Nat :=
  if earliest ≤ high then available + (high - earliest) * cap else 0

/-- A dropped candidate that is not slashed has a departure charge after `x`, by `high`.

Its exit lies after the current epoch of `x`, which is at least the PQ fork epoch. -/
theorem dropped_charge {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (pq : .pq ≤ x.fork) (upgraded : config.PQ_FORK_EPOCH ≤ getCurrentEpoch x.state)
    (high : Epoch) (late : getCurrentEpoch x.state ≤ high)
    (finite : high < FAR_FUTURE_EPOCH) (i : Nat) (dropped : i ∈ droppedCandidates x y high) (kept : slashedAt y.state i = false) :
    ∃ charge ∈ tail.departureCharges, charge.index = i ∧
      (getCurrentEpoch x.state).toNat < charge.epoch ∧ charge.epoch ≤ high.toNat := by
  simp only [droppedCandidates, Finset.mem_filter, Finset.mem_range] at dropped
  obtain ⟨inside, candidate, unset, gone⟩ := dropped
  obtain ⟨v, found⟩ : ∃ v, x.state.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  simp only [candidateAt, exitUnsetAt, found, Option.map_some, Option.getD_some,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at candidate unset
  have activeX : isActiveAt x.state (getCurrentEpoch x.state) i = true :=
    isActiveAt_eq_true_iff.mpr ⟨v, found, candidate.1⟩
  have stays := activeKept_of_chainSteps_of_pq tail.chainSteps pq (getCurrentEpoch x.state)
    (getCurrentEpoch_le_activityFixedEpoch _) i
  rw [activeX] at stays
  obtain ⟨w, foundY, activeY⟩ := isActiveAt_eq_true_iff.mp stays
  simp only [slashedAt, foundY, Option.map_some, Option.getD_some] at kept
  simp only [candidateAt, foundY, Option.map_some, Option.getD_some, kept, Bool.not_false,
    Bool.and_true] at gone
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_imp]
    at activeY gone
  have exitLe : w.exitEpoch ≤ high := by
    have := gone (UInt64.le_trans activeY.1 late)
    simpa [UInt64.not_lt] using this
  have after : getCurrentEpoch x.state < w.exitEpoch := activeY.2
  have assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    rw [far] at exitLe
    exact absurd (UInt64.lt_of_lt_of_le finite exitLe) (UInt64.lt_irrefl _)
  obtain ⟨charge, member, index, epoch⟩ :=
    departure_charge_of_assigned_lowered (config := config) tail i v w found foundY unset assigned
  have afterNat := UInt64.lt_iff_toNat_lt.mp after
  have exitNat := UInt64.le_iff_toNat_le.mp exitLe
  rcases epoch with epoch | ⟨-, fork⟩
  · exact ⟨charge, member, index, by omega, by omega⟩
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

/-- **Along a run from PQ, the candidates fall only as fast as the queues and slashings allow.**

Take a run from a PQ state `x`, whose current epoch is at least the PQ fork epoch, to `y`.

Count the candidates of `x` with no exit assigned that are not candidates of `high` at `y`.

There are at most as many as these terms:

- the candidates of `x` that are slashed at `y`;
- the departure charges of the run by `high` whose price, the effective balance, is below `p`;
- the two queue budgets through `high` divided by `p`.

A queue budget is its carry at `x` and its churn cap for each epoch from its open epoch at `x`.

`exitCap` and `cap` bound the exit and consolidation churn where each step starts. -/
theorem Run.candidates_decay {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (pq : .pq ≤ x.fork) (upgraded : config.PQ_FORK_EPOCH ≤ getCurrentEpoch x.state)
    (high : Epoch) (late : getCurrentEpoch x.state ≤ high) (finite : high < FAR_FUTURE_EPOCH)
    (p : Nat) (positive : 0 < p) (cap exitCap : Nat)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimit config u.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    (droppedCandidates x y high).card ≤ (slashedCandidates x y).card +
      (tail.departureCharges.filter fun c => c.epoch ≤ high.toNat ∧ c.amount < p).length +
      (queueBudget (x.state.earliestExitEpoch ex).toNat (x.state.exitBalanceToConsume ex).toNat
          high.toNat exitCap +
        queueBudget (x.state.earliestConsolidationEpoch ex).toNat
          (x.state.consolidationBalanceToConsume ex).toNat high.toNat cap) / p := by
  intro ex
  classical
  obtain ⟨exits, after, consolidations, covered, exitCases, consolidationTrace, exitCalls,
      consolidationCalls⟩ :=
    Run.departureCallTraces_seatsLowered tail ex cap exitCap indexable exitRates rates
  obtain ⟨-, rfl, exitTrace⟩ := exitCases.resolve_right fun ⟨early, _⟩ =>
    absurd (Nat.lt_of_lt_of_le early pq) (Nat.lt_irrefl _)
  set calls := exits ++ consolidations
  set D := droppedCandidates x y high
  set R := D.filter fun i => slashedAt y.state i = false
  -- Each dropped candidate that is not slashed has its charge and the queue call behind it.
  have pick : ∀ i ∈ R, ∃ pair : DepartureCharge × IndexedDepartureCall preset config,
      pair.1 ∈ tail.departureCharges ∧ pair.1.index = i ∧ pair.1.epoch ≤ high.toNat ∧
      pair.2 ∈ calls ∧ pair.2.index = some i ∧ pair.2.call.epoch.toNat ≤ high.toNat ∧
      pair.2.call.amount.toNat = pair.1.amount := by
    intro i member
    obtain ⟨inD, kept⟩ := Finset.mem_filter.mp member
    obtain ⟨charge, chargeMember, index, afterX, byHigh⟩ :=
      dropped_charge tail pq upgraded high late finite i inD kept
    rcases covered charge chargeMember with ⟨called, present, calledIndex, epoch, amount⟩ |
        ⟨-, fork⟩
    · refine ⟨(charge, called), chargeMember, index, byHigh, ?_, index ▸ calledIndex,
        epoch ▸ byHigh, amount⟩
      simpa [calls] using present
    · have := UInt64.le_iff_toNat_le.mp upgraded
      omega
  choose pair facts using pick
  -- The dropped candidates split into the slashed, the cheap and the others.
  have splitD : D.card = (D.filter fun i => slashedAt y.state i = true).card + R.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := D) (p := fun i => slashedAt y.state i = true)]
    congr 2
  have slashedLe : (D.filter fun i => slashedAt y.state i = true).card ≤
      (slashedCandidates x y).card := by
    apply Finset.card_le_card
    intro i member
    simp only [D, droppedCandidates, slashedCandidates, Finset.mem_filter] at member ⊢
    exact ⟨member.1.1, member.1.2.1, member.2⟩
  set C := R.attach.filter fun a => (pair a.1 a.2).1.amount < p
  set E := R.attach.filter fun a => ¬ (pair a.1 a.2).1.amount < p
  have splitR : R.card = C.card + E.card := by
    rw [← Finset.card_attach (s := R)]
    exact (Finset.card_filter_add_card_filter_not _).symm
  -- The cheap ones have distinct charges of the run, by their indices.
  have cheapLe : C.card ≤
      (tail.departureCharges.filter fun c => c.epoch ≤ high.toNat ∧ c.amount < p).length := by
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
          high.toNat exitCap +
        queueBudget (x.state.earliestConsolidationEpoch ex).toNat
          (x.state.consolidationBalanceToConsume ex).toNat high.toNat cap := by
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
      _ ≤ ∑ b ∈ (calls.filter fun c => c.call.epoch.toNat ≤ high.toNat).toFinset,
            b.call.amount.toNat := by
          apply Finset.sum_le_sum_of_subset
          intro b member
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp member
          obtain ⟨-, -, -, present, -, byHigh, -⟩ := facts a.1 a.2
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨present, byHigh⟩
      _ ≤ ((calls.filter fun c => c.call.epoch.toNat ≤ high.toNat).map
            fun c => c.call.amount.toNat).sum := sum_toFinset_le _ _
      _ ≤ _ := by
          have exitBound := trace_le_queueBudget exitTrace high.toNat exitCap (by
            intro call member
            obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
            exact exitCalls called (by simpa using present))
          have consolidationBound := trace_le_queueBudget consolidationTrace high.toNat cap (by
            intro call member
            obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
            exact consolidationCalls called present)
          simp only [List.filter_map, List.map_map] at exitBound consolidationBound
          simp only [calls, List.filter_append, List.map_append, List.sum_append]
          exact Nat.add_le_add exitBound consolidationBound
  have dearDiv : E.card ≤ _ / p := (Nat.le_div_iff_mul_le positive).mpr dearLe
  omega

end EthLib.Consensus.DirectSafety
