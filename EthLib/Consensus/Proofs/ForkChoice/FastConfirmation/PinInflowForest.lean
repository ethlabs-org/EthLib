module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinConsolidationInflow
public import EthLib.Consensus.Proofs.Transition.EffectiveRise
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowCredits
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowCaps
public import EthLib.Consensus.Proofs.Transition.InactivityLeakTrace
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The pin's consolidation inflow: where each charged source's stake ends

`pinConsolidationInflow` charges each due source of the finalized state's queue once.

A charged source can move into another charged source, which moves it on (a chain).

Each chain ends at one key outside the charged sources, its terminal (`pinInflowTerminal`).

The terminal reads only fin's queue and the call's epoch, so both branches read the same one.

`pinInflowShare T` sums the charged sources whose terminal is `T`.

The shares sum to at most the charge at coefficient 1 (`pinInflowShare_sum_le`).

The potential of a key `T` is what the sources counted for `T` and still queued can move.

A pass moves into `T` at most what that potential loses (`passPendingConsolidations_potential`).

From PQ so does an epoch whose counted sources earn nothing (`processEpoch_inflowPotential`).

A block raises no potential (`processBlock_inflowPotential`), since it keeps each cap of an exit.

These are the per-epoch steps of the run-level bound of pq-orbit-swarm task 349.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

/-! ## Chains of targets -/

namespace PinInflowChain

variable (inD : ℕ → Prop) [DecidablePred inD] (next : ℕ → ℕ)

/-- One hop along the queue: a source in the set moves to its target, any other key stays. -/
def hop (s : ℕ) : ℕ := if inD s then next s else s

/-- Where a source's chain of targets first leaves the set.

A chain that never leaves it ends at the source itself. -/
noncomputable def terminal (s : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, ¬ inD ((hop inD next)^[k] s) then (hop inD next)^[Nat.find h] s else s

/-- Once a chain has left the set, it stays where it is. -/
private theorem iterate_stays {s : ℕ} {k : ℕ} (out : ¬ inD ((hop inD next)^[k] s)) :
    ∀ j, (hop inD next)^[k + j] s = (hop inD next)^[k] s := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
    simp [hop, out]

/-- The terminal is any late enough iterate of a chain that leaves the set. -/
private theorem terminal_eq_iterate {s : ℕ} (h : ∃ k, ¬ inD ((hop inD next)^[k] s)) {K : ℕ}
    (late : Nat.find h ≤ K) : terminal inD next s = (hop inD next)^[K] s := by
  classical
  unfold terminal
  simp only [h, ↓reduceDIte]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le late
  exact (iterate_stays inD next (Nat.find_spec h) j).symm

/-- A source in the set shares its terminal with its target, unless both terminals stay in it. -/
private theorem terminal_next {s : ℕ} (member : inD s) :
    terminal inD next (next s) = terminal inD next s ∨
      (inD (terminal inD next s) ∧ inD (terminal inD next (next s))) := by
  classical
  have shift : ∀ k, (hop inD next)^[k + 1] s = (hop inD next)^[k] (next s) := by
    intro k
    rw [Function.iterate_succ_apply]
    simp [hop, member]
  by_cases h : ∃ k, ¬ inD ((hop inD next)^[k] (next s))
  · have h' : ∃ k, ¬ inD ((hop inD next)^[k] s) := by
      obtain ⟨k, out⟩ := h
      exact ⟨k + 1, by rw [shift]; exact out⟩
    left
    rw [terminal_eq_iterate inD next h (K := Nat.find h + Nat.find h') (Nat.le_add_right _ _),
      terminal_eq_iterate inD next h' (K := Nat.find h + Nat.find h' + 1) (by omega), shift]
  · have h' : ¬ ∃ k, ¬ inD ((hop inD next)^[k] s) := by
      rintro ⟨k, out⟩
      cases k with
      | zero => exact out member
      | succ k => exact h ⟨k, by rw [← shift]; exact out⟩
    right
    unfold terminal
    simp only [h, h', ↓reduceDIte]
    refine ⟨member, ?_⟩
    by_contra out
    exact h ⟨0, out⟩

/-- A source in the set whose target leaves it has that target as its terminal. -/
private theorem terminal_of_next_out {s : ℕ} (member : inD s) (out : ¬ inD (next s)) :
    terminal inD next s = next s := by
  rcases terminal_next inD next member with same | ⟨-, inside⟩
  · rw [← same]
    have h : ∃ k, ¬ inD ((hop inD next)^[k] (next s)) := ⟨0, out⟩
    rw [terminal_eq_iterate inD next h (K := 0) (by simp [Nat.find_eq_zero, out])]
    rfl
  · exfalso
    apply out
    have h : ∃ k, ¬ inD ((hop inD next)^[k] (next s)) := ⟨0, out⟩
    rw [terminal_eq_iterate inD next h (K := 0) (by simp [Nat.find_eq_zero, out])] at inside
    exact inside

end PinInflowChain

variable {preset : Preset} {fork : Fork}

/-! ## The chains of the finalized state's queue -/

/-- The charged entries of the finalized state's queue, or none before Electra. -/
def pinInflowQueue (state finalizedState : BeaconState preset fork) : List PendingConsolidation :=
  if electra : .pectra ≤ fork then
    pinInflowEntries state finalizedState (finalizedState.pendingConsolidations electra).data.toList
  else []

/-- Whether a position is the source of a charged entry. -/
def pinInflowCharged (state finalizedState : BeaconState preset fork) (i : ℕ) : Prop :=
  (pinInflowQueue state finalizedState).any (·.sourceIndex.toNat == i) = true

instance (state finalizedState : BeaconState preset fork) :
    DecidablePred (pinInflowCharged state finalizedState) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

/-- The target of a charged source's entry, or the position itself for any other. -/
def pinInflowNext (state finalizedState : BeaconState preset fork) (i : ℕ) : ℕ :=
  (((pinInflowQueue state finalizedState).find? (·.sourceIndex.toNat == i)).map
    (·.targetIndex.toNat)).getD i

/-- Where a charged source's chain of targets leaves the charged sources. -/
noncomputable def pinInflowTerminal (state finalizedState : BeaconState preset fork) (i : ℕ) : ℕ :=
  PinInflowChain.terminal (pinInflowCharged state finalizedState)
    (pinInflowNext state finalizedState) i

/-- What the charged sources with terminal `T` can move, each at `pinInflowMass` at `fin`. -/
noncomputable def pinInflowShare (state finalizedState : BeaconState preset fork) (T : ℕ) : ℕ :=
  (((pinInflowQueue state finalizedState).filter
      fun c => pinInflowTerminal state finalizedState c.sourceIndex.toNat = T).map
    fun c => pinInflowMass finalizedState c.sourceIndex.toNat).sum

/-- A list's masses, split by a label, sum over any set of labels to at most their total. -/
private theorem sum_filter_label_le {α : Type} (label mass : α → ℕ) (labels : Finset ℕ) :
    ∀ list : List α, ∑ T ∈ labels, ((list.filter fun a => label a = T).map mass).sum ≤
      (list.map mass).sum
  | [] => by simp
  | a :: rest => by
    have ih := sum_filter_label_le label mass labels rest
    have split : ∀ T : ℕ, (((a :: rest).filter fun a => label a = T).map mass).sum =
        (if label a = T then mass a else 0) +
          ((rest.filter fun a => label a = T).map mass).sum := by
      intro T
      simp only [List.filter_cons, decide_eq_true_eq]
      split <;> simp
    rw [Finset.sum_congr rfl fun T _ => split T, Finset.sum_add_distrib]
    simp only [List.map_cons, List.sum_cons]
    have one : ∑ T ∈ labels, (if label a = T then mass a else 0) ≤ mass a := by
      rw [Finset.sum_ite_eq]
      split <;> omega
    omega

/-- **The shares fit the charge.**

Over any set of terminals, the shares sum to at most the charge at coefficient 1. -/
theorem pinInflowShare_sum_le (state finalizedState : BeaconState preset fork) (T : Finset ℕ) :
    ∑ t ∈ T, pinInflowShare state finalizedState t ≤
      pinConsolidationInflow 1 state finalizedState := by
  have le := sum_filter_label_le (fun c : PendingConsolidation =>
    pinInflowTerminal state finalizedState c.sourceIndex.toNat)
    (fun c => pinInflowMass finalizedState c.sourceIndex.toNat) T
    (pinInflowQueue state finalizedState)
  have total : pinConsolidationInflow 1 state finalizedState =
      ((pinInflowQueue state finalizedState).map
        fun c => pinInflowMass finalizedState c.sourceIndex.toNat).sum := by
    unfold pinConsolidationInflow pinInflowQueue
    split <;> simp
  unfold pinInflowShare
  rw [total]
  exact le

/-- The sources selected for a terminal `T`: charged, with terminal `T`. -/
def pinInflowCounted (state finalizedState : BeaconState preset fork) (T : ℕ) (i : ℕ) : Prop :=
  pinInflowCharged state finalizedState i ∧ pinInflowTerminal state finalizedState i = T

noncomputable instance (state finalizedState : BeaconState preset fork) (T : ℕ) :
    DecidablePred (pinInflowCounted state finalizedState T) := by
  classical exact fun _ => inferInstance

/-- **Chains are closed.**

Let `T` be outside the charged sources, and take a charged entry.

If its target is `T` or a source counted for `T`, its source is counted for `T`.

The finalized state's sources are distinct, so the entry is its source's only one. -/
theorem pinInflowCounted_of_entry (state finalizedState : BeaconState preset fork) {T : ℕ}
    (outside : ¬ pinInflowCharged state finalizedState T)
    (distinct : ((pinInflowQueue state finalizedState).map (·.sourceIndex)).Nodup)
    {c : PendingConsolidation} (member : c ∈ pinInflowQueue state finalizedState)
    (lands : c.targetIndex.toNat = T ∨
      pinInflowCounted state finalizedState T c.targetIndex.toNat) :
    pinInflowCounted state finalizedState T c.sourceIndex.toNat := by
  have charged : pinInflowCharged state finalizedState c.sourceIndex.toNat := by
    unfold pinInflowCharged
    exact List.any_eq_true.mpr ⟨c, member, by simp⟩
  -- The entry is the first one with its source.
  have found : (pinInflowQueue state finalizedState).find?
      (·.sourceIndex.toNat == c.sourceIndex.toNat) = some c := by
    obtain ⟨d, found⟩ : ∃ d, (pinInflowQueue state finalizedState).find?
        (·.sourceIndex.toNat == c.sourceIndex.toNat) = some d := by
      cases h : (pinInflowQueue state finalizedState).find?
          (·.sourceIndex.toNat == c.sourceIndex.toNat) with
      | none => exact absurd (List.find?_eq_none.mp h c member) (by simp)
      | some d => exact ⟨d, rfl⟩
    have dMember := List.mem_of_find?_eq_some found
    have dSource : d.sourceIndex = c.sourceIndex := by
      have := List.find?_some found
      simpa using UInt64.toNat_inj.mp (by simpa using this)
    have same := List.inj_on_of_nodup_map distinct dMember member dSource
    rw [found, same]
  have next : pinInflowNext state finalizedState c.sourceIndex.toNat = c.targetIndex.toNat := by
    simp [pinInflowNext, found]
  refine ⟨charged, ?_⟩
  unfold pinInflowTerminal
  rcases lands with target | ⟨inside, terminal⟩
  · subst target
    rw [PinInflowChain.terminal_of_next_out _ _ charged (by rw [next]; exact outside), next]
  · rcases PinInflowChain.terminal_next (pinInflowCharged state finalizedState)
      (pinInflowNext state finalizedState) charged with same | ⟨-, still⟩
    · rw [← same, next]; exact terminal
    · rw [next] at still
      unfold pinInflowTerminal at terminal
      rw [terminal] at still
      exact absurd still outside

/-! ## A pass over the queue -/


/-- Whether the validator at a position is in the registry and not slashed. -/
def unslashedAt (state : BeaconState preset fork) (i : ℕ) : Bool :=
  (state.validators.data[i]?).any (!·.slashed)

/-- What the counted entries of a queue can still move: each source at `pinInflowMass`.

An entry counts when `counted` selects its source and that source is not slashed. -/
def inflowPotential (counted : ℕ → Prop) [DecidablePred counted] (state : BeaconState preset fork)
    (queue : List PendingConsolidation) : ℕ :=
  ((queue.filter fun c =>
      decide (counted c.sourceIndex.toNat) && unslashedAt state c.sourceIndex.toNat).map
    fun c => pinInflowMass state c.sourceIndex.toNat).sum

theorem inflowPotential_nil (counted : ℕ → Prop) [DecidablePred counted]
    (state : BeaconState preset fork) : inflowPotential counted state [] = 0 := rfl

theorem inflowPotential_cons (counted : ℕ → Prop) [DecidablePred counted]
    (state : BeaconState preset fork) (c : PendingConsolidation)
    (rest : List PendingConsolidation) :
    inflowPotential counted state (c :: rest) =
      (if counted c.sourceIndex.toNat ∧ unslashedAt state c.sourceIndex.toNat = true then
        pinInflowMass state c.sourceIndex.toNat else 0) + inflowPotential counted state rest := by
  unfold inflowPotential
  simp only [List.filter_cons, Bool.and_eq_true, decide_eq_true_eq]
  split <;> simp_all

/-- With the registry fixed, a mass rises by at most what the balance rises. -/
private theorem pinInflowMass_le_of_balance {s t : BeaconState preset fork}
    (same : t.validators = s.validators) {i δ : ℕ}
    (le : actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i + δ) :
    pinInflowMass t i ≤ pinInflowMass s i + δ := by
  unfold pinInflowMass balanceAt
  unfold actualBalanceAt at le
  dsimp only at le
  rw [same]
  omega

private theorem unslashedAt_of_same {s t : BeaconState preset fork}
    (same : t.validators = s.validators) (i : ℕ) : unslashedAt t i = unslashedAt s i := by
  simp [unslashedAt, same]

/-- With the registry fixed and one balance raised by `δ`, a queue keeps its potential.

No entry of the queue has that position as its source. -/
private theorem inflowPotential_le_off (counted : ℕ → Prop) [DecidablePred counted]
    {s t : BeaconState preset fork} (same : t.validators = s.validators) {y δ : ℕ}
    (le : ∀ i, actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i + if i = y then δ else 0) :
    ∀ (queue : List PendingConsolidation), (∀ c ∈ queue, c.sourceIndex.toNat ≠ y) →
      inflowPotential counted t queue ≤ inflowPotential counted s queue
  | [], _ => le_rfl
  | c :: rest, off => by
    have ih := inflowPotential_le_off counted same le rest
      (fun c' member => off c' (List.mem_cons_of_mem _ member))
    have mass := pinInflowMass_le_of_balance same (le c.sourceIndex.toNat)
    simp only [off c List.mem_cons_self, ite_false, Nat.add_zero] at mass
    rw [inflowPotential_cons, inflowPotential_cons, unslashedAt_of_same same]
    split <;> omega

/-- With the registry fixed and one balance raised by `δ`, the potential rises by at most `δ`.

Only a counted source at that position gains, and the sources are distinct. -/
private theorem inflowPotential_le_of_credit (counted : ℕ → Prop) [DecidablePred counted]
    {s t : BeaconState preset fork} (same : t.validators = s.validators) {y δ : ℕ}
    (le : ∀ i, actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i + if i = y then δ else 0) :
    ∀ (queue : List PendingConsolidation), (queue.map (·.sourceIndex)).Nodup →
      inflowPotential counted t queue ≤
        inflowPotential counted s queue + if counted y then δ else 0
  | [], _ => by simp [inflowPotential]
  | c :: rest, nodup => by
    obtain ⟨notRest, restNodup⟩ := List.nodup_cons.mp nodup
    have mass := pinInflowMass_le_of_balance same (le c.sourceIndex.toNat)
    rw [inflowPotential_cons, inflowPotential_cons, unslashedAt_of_same same]
    by_cases hy : c.sourceIndex.toNat = y
    · have off : ∀ c' ∈ rest, c'.sourceIndex.toNat ≠ y := by
        intro c' member same'
        apply notRest
        rw [List.mem_map]
        exact ⟨c', member, UInt64.toNat_inj.mp (same'.trans hy.symm)⟩
      have restLe := inflowPotential_le_off counted same le rest off
      simp only [hy, ite_true] at mass
      subst hy
      split <;> split <;> simp_all <;> omega
    · have ih := inflowPotential_le_of_credit counted same le rest restNodup
      simp only [hy, ite_false, Nat.add_zero] at mass
      split <;> omega

/-- A list's terms that all vanish sum to `0`. -/
private theorem sum_map_eq_zero {α : Type} {f : α → ℕ} :
    ∀ {list : List α}, (∀ a ∈ list, f a = 0) → (list.map f).sum = 0
  | [], _ => rfl
  | a :: rest, zero => by
    simp only [List.map_cons, List.sum_cons, zero a List.mem_cons_self,
      sum_map_eq_zero (fun b member => zero b (List.mem_cons_of_mem _ member))]

/-- **The pass's potential.**

A pass over a queue moves some stake into a key `T` outside the counted sources.

Add what the counted entries it leaves can still move.

The sum is at most what the counted entries could move before the pass.

The counted sources are distinct, and each source's effective balance is within its cap.

The unslashed sources withdraw in queue order, so every entry that can pay is read.

An entry that can pay into `T` or into a counted source is itself counted. -/
theorem passPendingConsolidations_potential (counted : ℕ → Prop) [DecidablePred counted] {T : ℕ}
    (notCounted : ¬ counted T) {next : Epoch} :
    ∀ {list : List PendingConsolidation} {s : BeaconState preset fork} {result},
      passPendingConsolidations next s list = .ok result →
      (list.map (·.sourceIndex)).Nodup →
      (∀ c ∈ list, ∀ v, s.validators.data[c.sourceIndex.toNat]? = some v →
        v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork v) →
      list.Pairwise (fun a b => ∀ v w, s.validators.data[a.sourceIndex.toNat]? = some v →
        s.validators.data[b.sourceIndex.toNat]? = some w → v.slashed = false →
          v.withdrawableEpoch ≤ w.withdrawableEpoch) →
      (∀ c ∈ list, 0 < consolidationGain s next c →
        (c.targetIndex.toNat = T ∨ counted c.targetIndex.toNat) → counted c.sourceIndex.toNat) →
      (list.map fun c => if c.targetIndex.toNat = T then consolidationGain s next c else 0).sum +
          inflowPotential counted result.1 (list.drop result.2) ≤
        inflowPotential counted s list
  | [], _, _, computed, _, _, _, _ => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | consolidation :: rest, s, result, computed, nodup, capped, sorted, closed => by
    obtain ⟨notRest, restNodup⟩ := List.nodup_cons.mp nodup
    obtain ⟨headOrder, restSorted⟩ := List.pairwise_cons.mp sorted
    have restClosed : ∀ c ∈ rest, 0 < consolidationGain s next c →
        (c.targetIndex.toNat = T ∨ counted c.targetIndex.toNat) → counted c.sourceIndex.toNat :=
      fun c member => closed c (List.mem_cons_of_mem _ member)
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source sourceOk
    have sourceRead := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp sourceOk)
    split at computed
    · -- A slashed source is read and dropped: it moves nothing.
      rename_i flagged
      split at computed
      · cases computed
      rename_i recur
      cases computed
      have ih := passPendingConsolidations_potential counted notCounted recur restNodup
        (fun c member => capped c (List.mem_cons_of_mem _ member)) restSorted restClosed
      have zero : consolidationGain s next consolidation = 0 := by
        simp [consolidationGain, sourceRead, flagged]
      simp only [List.map_cons, List.sum_cons, zero, ite_self, Nat.zero_add,
        List.drop_succ_cons]
      rw [inflowPotential_cons]
      omega
    split at computed
    · -- The pass stops: this source and every later unslashed one cannot withdraw yet.
      rename_i notSlashed waiting
      cases computed
      have clear : source.slashed = false := by simpa using notSlashed
      have zero : ∀ c ∈ consolidation :: rest, consolidationGain s next c = 0 := by
        intro c member
        unfold consolidationGain
        split
        · rename_i w read
          split
          · rename_i due
            exfalso
            rcases List.mem_cons.mp member with rfl | later
            · rw [sourceRead, Option.some.injEq] at read
              subst read
              exact absurd due.2 (by simpa using waiting)
            · have order := headOrder c later source w sourceRead read clear
              have := UInt64.le_trans order due.2
              exact absurd this (by simpa using waiting)
          · rfl
        · rfl
      have sumZero := sum_map_eq_zero (f := fun c =>
        if c.targetIndex.toNat = T then consolidationGain s next c else 0)
        (list := consolidation :: rest) (fun c member => by simp [zero c member])
      simp only [List.drop_zero]
      omega
    rename_i notSlashed waiting
    split at computed
    · cases computed
    rename_i balance balanceOk
    split at computed
    · cases computed
    rename_i loweredState loweredOk
    split at computed
    · cases computed
    rename_i raisedState raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    have lowered := liftAccessor_ok.mp loweredOk
    have raised := liftAccessor_ok.mp raisedOk
    have validators : raisedState.validators = s.validators :=
      (increaseBalance_validators raised).trans (decreaseBalance_validators lowered)
    have gains : ∀ c, consolidationGain raisedState next c = consolidationGain s next c := by
      intro c
      simp only [consolidationGain, validators]
    have ih := passPendingConsolidations_potential counted notCounted recur restNodup
      (by rw [validators]; exact fun c member => capped c (List.mem_cons_of_mem _ member))
      (by rw [validators]; exact restSorted)
      (by simpa only [gains] using restClosed)
    simp only [gains] at ih
    -- The transfer raises one balance, the target's, by what it moves.
    have credit : ∀ i, actualBalanceAt ⟨fork, raisedState⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i +
        if i = consolidation.targetIndex.toNat then
          (min balance source.effectiveBalance).toNat else 0 := by
      intro i
      rw [actualBalanceAt_increaseBalance raised i, actualBalanceAt_decreaseBalance lowered i]
      split <;> split <;> split <;> omega
    have rise := inflowPotential_le_of_credit counted validators credit rest restNodup
    have clear : source.slashed = false := by simpa using notSlashed
    have due : source.withdrawableEpoch ≤ next := UInt64.not_lt.mp waiting
    have gainHead : consolidationGain s next consolidation = source.effectiveBalance.toNat := by
      simp [consolidationGain, sourceRead, clear, due]
    have movedLe : (min balance source.effectiveBalance).toNat ≤ source.effectiveBalance.toNat :=
      by rw [UInt64.min_def]; split <;> simp_all [UInt64.le_iff_toNat_le]
    have capLe :=
      UInt64.le_iff_toNat_le.mp (capped consolidation List.mem_cons_self source sourceRead)
    have massHead :
        source.effectiveBalance.toNat ≤ pinInflowMass s consolidation.sourceIndex.toNat := by
      unfold pinInflowMass balanceAt
      simp only [sourceRead, Option.map_some, Option.getD_some]
      omega
    have unslHead : unslashedAt s consolidation.sourceIndex.toNat = true := by
      simp [unslashedAt, sourceRead, clear]
    have pay := closed consolidation List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.drop_succ_cons, gainHead]
    rw [inflowPotential_cons]
    simp only [unslHead, and_true]
    by_cases target : consolidation.targetIndex.toNat = T
    · have notY : ¬ counted consolidation.targetIndex.toNat := by rw [target]; exact notCounted
      simp only [notY, ite_false, Nat.add_zero] at rise
      simp only [target, ite_true]
      by_cases positive : 0 < source.effectiveBalance.toNat
      · have counts := pay (by rw [gainHead]; exact positive) (.inl target)
        simp only [counts, ite_true]
        omega
      · omega
    · simp only [target, ite_false, Nat.zero_add]
      by_cases countsY : counted consolidation.targetIndex.toNat
      · simp only [countsY, ite_true] at rise
        by_cases positive : 0 < source.effectiveBalance.toNat
        · have counts := pay (by rw [gainHead]; exact positive) (.inr countsY)
          simp only [counts, ite_true]
          omega
        · split <;> omega
      · simp only [countsY, ite_false, Nat.add_zero] at rise
        split <;> omega

/-! ## One epoch -/

section Epoch

variable {config : Config} {checks : SignatureChecks}

/-- A step keeps what the inflow reads of each validator that has an exit.

Its effective balance, credentials, slashed flag and exit stay.

Its withdrawable epoch stays while it is unslashed. -/
def ExitedKept (s t : BeaconState preset fork) : Prop :=
  ∀ (i : ℕ) (v : Validator), s.validators.data[i]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    ∃ w, t.validators.data[i]? = some w ∧ w.effectiveBalance = v.effectiveBalance ∧
      w.withdrawalCredentials = v.withdrawalCredentials ∧ w.sweepThreshold = v.sweepThreshold ∧
      w.slashed = v.slashed ∧
      w.exitEpoch = v.exitEpoch ∧ v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
      (v.slashed = false → w.withdrawableEpoch = v.withdrawableEpoch)

theorem ExitedKept.of_validators {s t : BeaconState preset fork}
    (same : t.validators = s.validators) : ExitedKept s t :=
  fun _ v found _ => ⟨v, by rw [same]; exact found, rfl, rfl, rfl, rfl, rfl,
    UInt64.le_iff_toNat_le.mpr le_rfl, fun _ => rfl⟩

theorem ExitedKept.trans {s m t : BeaconState preset fork} (one : ExitedKept s m)
    (two : ExitedKept m t) : ExitedKept s t := by
  intro i v found exited
  obtain ⟨w, wFound, e1, c1, t1, s1, x1, l1, d1⟩ := one i v found exited
  obtain ⟨u, uFound, e2, c2, t2, s2, x2, l2, d2⟩ := two i w wFound (by rw [x1]; exact exited)
  exact ⟨u, uFound, e2.trans e1, c2.trans c1, t2.trans t1, s2.trans s1, x2.trans x1,
    UInt64.le_trans l1 l2, fun clear => (d2 (s1.trans clear)).trans (d1 clear)⟩

/-- A potential does not rise when each counted source keeps to its earlier state.

Such a source, unslashed later, was unslashed before, and its mass has not risen. -/
theorem inflowPotential_le_of_le (counted : ℕ → Prop) [DecidablePred counted]
    {s t : BeaconState preset fork} :
    ∀ (queue : List PendingConsolidation),
      (∀ c ∈ queue, counted c.sourceIndex.toNat → unslashedAt t c.sourceIndex.toNat = true →
        unslashedAt s c.sourceIndex.toNat = true ∧
          pinInflowMass t c.sourceIndex.toNat ≤ pinInflowMass s c.sourceIndex.toNat) →
      inflowPotential counted t queue ≤ inflowPotential counted s queue
  | [], _ => le_rfl
  | c :: rest, le => by
    have ih := inflowPotential_le_of_le counted rest
      (fun c' member => le c' (List.mem_cons_of_mem _ member))
    rw [inflowPotential_cons, inflowPotential_cons]
    split
    · rename_i h
      obtain ⟨unsl, mass⟩ := le c List.mem_cons_self h.1 h.2
      simp only [h.1, unsl, and_self, ite_true]
      omega
    · split <;> omega

/-- The pending consolidations keep the registry. -/
private theorem processPendingConsolidations_validators {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (computed : processPendingConsolidations s electra = .ok t) :
    t.validators = s.validators := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  split at computed
  · cases computed
  rename_i passed
  cases computed
  exact (passConsolidations_gain passed).1

/-- The balance at a position, read with `0` for a missing one, is not raised. -/
private theorem actual_le_of_balanceNotRaised {s t : BeaconState preset fork} {i : ℕ}
    (kept : BalanceNotRaised i s t) :
    actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i := by
  unfold actualBalanceAt
  cases read : t.balances.data[i]? with
  | none => simp
  | some later =>
    obtain ⟨earlier, found, le⟩ := kept later read
    simp only [found, Option.map_some, Option.getD_some]
    exact UInt64.le_iff_toNat_le.mp le

/-- **An epoch's potential.**

From PQ, an epoch moves into a key `T` outside the counted sources at most what they lose.

The read is each queued entry's `consolidationGain` at the epoch's input, for entries into `T`.

Every queued source has an exit and an effective balance within its cap.

The sources are distinct and withdraw in queue order, unless slashed.

A counted source that is not slashed earns nothing of its own in the epoch.

It is ineligible for rewards, and it cannot withdraw before the next epoch, so its deposits wait.
-/
theorem processEpoch_inflowPotential (pq : .pq ≤ fork) {c t : BeaconState preset fork}
    (ok : processEpoch config checks c = .ok t) (indexable : c.RegistryIndexable)
    (counted : ℕ → Prop) [DecidablePred counted] {T : ℕ} (notCounted : ¬ counted T)
    (nodup : (((c.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList).map
      (·.sourceIndex)).Nodup)
    (sources : ∀ e ∈ (c.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
      ∃ v, c.validators.data[e.sourceIndex.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork v)
    (sorted : (c.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList.Pairwise
      (fun a b => ∀ v w, c.validators.data[a.sourceIndex.toNat]? = some v →
        c.validators.data[b.sourceIndex.toNat]? = some w → v.slashed = false →
          v.withdrawableEpoch ≤ w.withdrawableEpoch))
    (closed : ∀ e ∈ (c.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
      0 < consolidationGain c (getCurrentEpoch c + 1) e →
        (e.targetIndex.toNat = T ∨ counted e.targetIndex.toNat) → counted e.sourceIndex.toNat)
    (quiet : ∀ e ∈ (c.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
      counted e.sourceIndex.toNat → ∀ v, c.validators.data[e.sourceIndex.toNat]? = some v →
        v.slashed = false → eligibleAtPosition c v e.sourceIndex.toNat = false ∧
          (getCurrentEpoch c).toNat < v.withdrawableEpoch.toNat) :
    (((c.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList).map fun e =>
        if e.targetIndex.toNat = T then consolidationGain c (getCurrentEpoch c + 1) e
        else 0).sum +
      inflowPotential counted t
          (t.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ≤
        inflowPotential counted c
          (c.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  -- Justification and the inactivity scores keep the registry, the balances and the slot.
  obtain ⟨a, b, head, rewOk, tail⟩ := processEpoch_cut .rewards ok
  have headKept : a.validators = c.validators ∧ a.balances = c.balances ∧ a.slot = c.slot ∧
      SetsKept c a := by
    refine head.transport
      (R := fun x y : BeaconState preset fork =>
        y.validators = x.validators ∧ y.balances = x.balances ∧ y.slot = x.slot ∧ SetsKept x y)
      (fun x => ⟨rfl, rfl, rfl, .refl x⟩)
      (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
        one.2.2.2.trans two.2.2.2⟩) ?_
    intro k member x y step
    have edge := EpochStage.action_cases.mp step
    have records := edge.records (by revert member; cases k <;> decide)
    exact ⟨records.1, records.2.1, records.2.2.2.2,
      setsKept_epochStage (by revert member; cases k <;> decide) step⟩
  have rewEdge : processRewardsAndPenalties config a = .ok b := by
    simpa [EpochStage.action] using rewOk
  have bFrame := processRewardsAndPenalties_frame rewEdge
  have bValidators : b.validators = a.validators := by rw [bFrame]
  have bSlot : b.slot = a.slot := by rw [bFrame]
  have bQueue : SamePendingQueue a b := (EpochStage.action_cases.mp rewOk).samePendingQueue nofun
  -- The rewards leave an ineligible balance alone.
  have rewardsLe : ∀ (i : ℕ) (v : Validator), c.validators.data[i]? = some v →
      eligibleAtPosition c v i = false →
        actualBalanceAt ⟨fork, b⟩ i ≤ actualBalanceAt ⟨fork, c⟩ i := by
    intro i v found ineligible
    have inside : i < a.validators.data.size := by
      rw [headKept.1]; exact (Array.getElem?_eq_some_iff.mp found).1
    have aAt : a.validators.data[i] = v := by
      have := (Array.getElem?_eq_some_iff.mp found).2
      simp only [headKept.1]; exact this
    have rewardsKept : ∀ bal, a.balances.data[i]? = some bal → b.balances.data[i]? = some bal := by
      intro bal read
      refine processRewardsAndPenalties_balance_of_ineligible_pq pq
        (by unfold BeaconState.RegistryIndexable; rw [headKept.1]; exact indexable) rewEdge inside
        ?_ read
      rw [aAt]
      have prev : getPreviousEpoch a = getPreviousEpoch c := by
        simp only [getPreviousEpoch, getCurrentEpoch, headKept.2.2.1]
      have sets : ∀ e, getAttestingSet a pq e = getAttestingSet c pq e :=
        fun e => headKept.2.2.2.getAttestingSet_eq pq e
      simpa only [eligibleAtPosition, getActiveValidatorIndices, headKept.1, prev, sets]
        using ineligible
    have ba : actualBalanceAt ⟨fork, b⟩ i = actualBalanceAt ⟨fork, a⟩ i := by
      unfold actualBalanceAt
      cases read : a.balances.data[i]? with
      | none =>
        have none : b.balances.data[i]? = none := by
          by_cases genesis : getCurrentEpoch a = GENESIS_EPOCH
          · obtain rfl := Except.ok.inj
              ((processRewardsAndPenalties_genesis config genesis).symm.trans rewEdge)
            exact read
          · obtain ⟨_, _, _, _, _, _, _, applied⟩ :=
              processRewardsAndPenalties_balances_of_altair (Nat.le_trans (by decide) pq) genesis
                rewEdge
            rw [(applied i).1 inside, read]; rfl
        simp [none]
      | some bal => simp [rewardsKept bal read]
    have ac : actualBalanceAt ⟨fork, a⟩ i = actualBalanceAt ⟨fork, c⟩ i := by
      simp only [actualBalanceAt, headKept.2.1]
    omega
  -- The registry updates, the slashings and the eth1 reset raise no balance.
  obtain ⟨r, d, between, depOk, tail2⟩ :=
    EpochTrace.cut_after (first := .rewards) (last := .pendingDeposits) (by decide) tail
  have rKept : (∀ i, BalanceNotRaised i b r) ∧ ExitedKept b r ∧ r.slot = b.slot ∧
      SamePendingQueue b r := by
    refine between.transport
      (R := fun x y : BeaconState preset fork =>
        (∀ i, BalanceNotRaised i x y) ∧ ExitedKept x y ∧ y.slot = x.slot ∧ SamePendingQueue x y)
      (fun x => ⟨fun i => .refl i x, .of_validators rfl, rfl, rfl⟩)
      (fun one two => ⟨fun i => (one.1 i).trans (two.1 i), one.2.1.trans two.2.1,
        two.2.2.1.trans one.2.2.1, (two.2.2.2 : _ = _).trans one.2.2.2⟩) ?_
    intro k member x y step
    have edge := EpochStage.action_cases.mp step
    refine ⟨?_, ?_, edge.slot_eq, edge.samePendingQueue (by revert member; cases k <;> decide)⟩
    · intro i
      cases k
      case registry =>
        exact .of_balances
          (processRegistryUpdates_balances (by simpa [EpochStage.Edge] using edge)) i
      case slashings =>
        exact balanceNotRaised_processSlashings (by simpa [EpochStage.Edge] using edge) i
      case eth1Reset =>
        exact .of_balances (edge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩) i
      all_goals exact absurd member (by decide)
    · cases k
      case registry =>
        have computed : processRegistryUpdates config x = .ok y := by
          simpa [EpochStage.Edge] using edge
        have kept := (processRegistryUpdates_kept computed).1
        have registry := edge.registryKept
        intro i v found exited
        obtain ⟨w, wFound, key, effective, credentials, flag, threshold⟩ := kept i v found
        obtain ⟨w', wFound', life⟩ := registry.life.validators i v found
        obtain rfl := Option.some.inj (wFound.symm.trans wFound')
        obtain ⟨later, same⟩ := registry.withdrawable i v w found wFound exited
        refine ⟨w, wFound, effective, credentials, threshold, flag, life.exitEpoch exited, later,
          fun clear => ?_⟩
        rcases same with flagged | same
        · rw [flag] at flagged; rw [clear] at flagged; cases flagged
        · exact same
      case slashings =>
        have computed : processSlashings x = .ok y := by simpa [EpochStage.Edge] using edge
        have frame := processSlashings_frame computed
        exact .of_validators (by rw [frame])
      case eth1Reset =>
        exact .of_validators (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).1
      all_goals exact absurd member (by decide)
  have rEpoch : getCurrentEpoch r = getCurrentEpoch c := by
    simp only [getCurrentEpoch, rKept.2.2.1, bSlot, headKept.2.2.1]
  -- The pending deposits keep every validator.
  have depEdge : processPendingDeposits config checks r electra = .ok d := by
    simpa [EpochStage.action, electra, processPendingDepositsAtFork] using depOk
  have depEdge' := EpochStage.action_cases.mp depOk
  have dSlot : d.slot = c.slot := by rw [depEdge'.slot_eq, rKept.2.2.1, bSlot, headKept.2.2.1]
  have dEpoch : getCurrentEpoch d = getCurrentEpoch c := by simp only [getCurrentEpoch, dSlot]
  have dQueue : d.pendingConsolidations = c.pendingConsolidations := by
    have q1 : SamePendingQueue r d := depEdge'.samePendingQueue nofun
    have q2 : SamePendingQueue c a := by
      unfold SamePendingQueue
      exact head.transport (R := SamePendingQueue) (fun _ => rfl)
        (fun one two => (two : _ = _).trans one) (fun k member _ _ step =>
          (EpochStage.action_cases.mp step).samePendingQueue (by revert member; cases k <;> decide))
    exact (q1 : _ = _).trans ((rKept.2.2.2 : _ = _).trans ((bQueue : _ = _).trans q2))
  have crKept : ExitedKept c r :=
    (ExitedKept.of_validators headKept.1).trans
      ((ExitedKept.of_validators bValidators).trans rKept.2.1)
  have cdKept : ExitedKept c d := crKept.trans fun i v found _ =>
    ⟨v, processPendingDeposits_getElem? depEdge i v found, rfl, rfl, rfl, rfl, rfl,
      UInt64.le_iff_toNat_le.mpr le_rfl, fun _ => rfl⟩
  -- A counted, unslashed source keeps its balance up to the pass.
  have dLe : ∀ e ∈ (c.pendingConsolidations electra).data.toList, counted e.sourceIndex.toNat →
      ∀ v, c.validators.data[e.sourceIndex.toNat]? = some v → v.slashed = false →
        actualBalanceAt ⟨fork, d⟩ e.sourceIndex.toNat ≤
          actualBalanceAt ⟨fork, c⟩ e.sourceIndex.toNat := by
    intro e member counts v found clear
    obtain ⟨ineligible, held⟩ := quiet e member counts v found clear
    obtain ⟨v', found', exited, -⟩ := sources e member
    obtain rfl : v = v' := Option.some.inj (found.symm.trans found')
    obtain ⟨w, wFound, -, -, -, -, wExit, -, wHeld⟩ := crKept _ v found exited
    have dBalance : d.balances.data[e.sourceIndex.toNat]? = r.balances.data[e.sourceIndex.toNat]? :=
      PinDrift.Internal.processPendingDeposits_exited_balance depEdge wFound
        (by
          rw [wExit]
          have : v.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun h => exited (UInt64.toNat_inj.mp h)
          have := v.exitEpoch.toNat_lt
          omega)
        (by rw [rEpoch, wHeld clear]; exact held)
    have dr : actualBalanceAt ⟨fork, d⟩ e.sourceIndex.toNat =
        actualBalanceAt ⟨fork, r⟩ e.sourceIndex.toNat := by
      simp only [actualBalanceAt, dBalance]
    have rb := actual_le_of_balanceNotRaised (rKept.1 e.sourceIndex.toNat)
    have bc := rewardsLe _ v found ineligible
    omega
  -- The pass, and the stages after it.
  obtain ⟨d', n, between2, consOk, tail3⟩ :=
    EpochTrace.cut_after (first := .pendingDeposits) (last := .pendingConsolidations) (by decide)
      tail2
  have dd : d' = d := by
    have empty : EpochStage.stagesBetween .pendingDeposits .pendingConsolidations = [] := by decide
    rw [empty] at between2
    cases between2; rfl
  subst dd
  have consEdge : processPendingConsolidations d' electra = .ok n := by
    simpa [EpochStage.action, electra] using consOk
  obtain ⟨result, passed, nBalances, nQueue⟩ := processPendingConsolidations_pass consEdge
  have nValidators : n.validators = d'.validators :=
    processPendingConsolidations_validators consEdge
  have resultValidators : result.1.validators = d'.validators := (passConsolidations_gain passed).1
  have tailKept : t.balances = n.balances ∧ t.pendingConsolidations = n.pendingConsolidations ∧
      ∀ (i : ℕ) (w : Validator), n.validators.data[i]? = some w → ∃ u,
        t.validators.data[i]? = some u ∧ u.withdrawalCredentials = w.withdrawalCredentials ∧
          u.sweepThreshold = w.sweepThreshold ∧ u.slashed = w.slashed ∧
          u.effectiveBalance.toNat ≤
            max w.effectiveBalance.toNat (actualBalanceAt ⟨fork, n⟩ i) := by
    refine tail3.transport
      (R := fun x y : BeaconState preset fork =>
        y.balances = x.balances ∧ y.pendingConsolidations = x.pendingConsolidations ∧
          ∀ (i : ℕ) (w : Validator), x.validators.data[i]? = some w → ∃ u,
            y.validators.data[i]? = some u ∧ u.withdrawalCredentials = w.withdrawalCredentials ∧
              u.sweepThreshold = w.sweepThreshold ∧ u.slashed = w.slashed ∧
              u.effectiveBalance.toNat ≤
                max w.effectiveBalance.toNat (actualBalanceAt ⟨fork, x⟩ i))
      (fun x => ⟨rfl, rfl, fun i w found => ⟨w, found, rfl, rfl, rfl, Nat.le_max_left _ _⟩⟩)
      (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, fun i w found => by
        obtain ⟨u, uFound, c1, t1, s1, e1⟩ := one.2.2 i w found
        obtain ⟨u', uFound', c2, t2, s2, e2⟩ := two.2.2 i u uFound
        refine ⟨u', uFound', c2.trans c1, t2.trans t1, s2.trans s1, ?_⟩
        simp only [actualBalanceAt, one.1] at e1 e2 ⊢
        omega⟩) ?_
    intro k member x y step
    have edge := EpochStage.action_cases.mp step
    cases k
    case effectiveBalances =>
      have computed : processEffectiveBalanceUpdates x = .ok y := by
        simpa [EpochStage.Edge] using edge
      have frame := processEffectiveBalanceUpdates_frame computed
      refine ⟨by rw [frame], by rw [frame], fun i w found => ?_⟩
      obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned computed found
      obtain ⟨effective, read, updated⟩ :=
        processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap computed found owned
      refine ⟨_, read, rfl, rfl, rfl, ?_⟩
      have le := updatedEffectiveBalance_le_max updated
      simp only [actualBalanceAt, owned, Option.map_some, Option.getD_some]
      exact le
    all_goals first
      | exact absurd member (by decide)
      | exact
          (have records := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
          ⟨records.2.1, records.2.2.1, fun i w found =>
            ⟨w, by rw [records.1]; exact found, rfl, rfl, rfl, Nat.le_max_left _ _⟩⟩)
  -- The read at the pass is the read at the epoch's input.
  have gains : ∀ e ∈ (c.pendingConsolidations electra).data.toList,
      consolidationGain d' (getCurrentEpoch d' + 1) e =
        consolidationGain c (getCurrentEpoch c + 1) e := by
    intro e member
    obtain ⟨v, found, exited, -⟩ := sources e member
    obtain ⟨w, wFound, effective, -, -, flag, -, -, held⟩ := cdKept _ v found exited
    rw [dEpoch]
    unfold consolidationGain
    simp only [found, wFound]
    cases clear : v.slashed
    · simp [held clear, effective, flag, clear]
    · simp [flag, clear]
  have queueList : (d'.pendingConsolidations electra).data.toList =
      (c.pendingConsolidations electra).data.toList := by rw [dQueue]
  -- What the pass reads at each queued source.
  have readD : ∀ e ∈ (c.pendingConsolidations electra).data.toList, ∀ w,
      d'.validators.data[e.sourceIndex.toNat]? = some w → ∃ v,
        c.validators.data[e.sourceIndex.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork v ∧
        w.effectiveBalance = v.effectiveBalance ∧
        w.withdrawalCredentials = v.withdrawalCredentials ∧ w.sweepThreshold = v.sweepThreshold ∧
        w.slashed = v.slashed ∧ v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
        (v.slashed = false → w.withdrawableEpoch = v.withdrawableEpoch) := by
    intro e member w wRead
    obtain ⟨v, found, exited, capped⟩ := sources e member
    obtain ⟨w', wFound, effective, credentials, threshold, flag, -, later, held⟩ :=
      cdKept _ v found exited
    obtain rfl := Option.some.inj (wFound.symm.trans wRead)
    exact ⟨v, found, exited, capped, effective, credentials, threshold, flag, later, held⟩
  have pass := passPendingConsolidations_potential counted notCounted
    (list := (d'.pendingConsolidations electra).data.toList)
    passed
    (by rw [queueList]; exact nodup)
    (by
      rw [queueList]
      intro e member w wRead
      obtain ⟨v, -, -, capped, effective, credentials, threshold, -, -, -⟩ := readD e member w wRead
      rw [effective, withdrawalMaxEffectiveBalance_of_credentials credentials threshold]
      exact capped)
    (by
      rw [queueList]
      refine sorted.imp_of_mem fun {a b} aMember bMember order => ?_
      intro v' w' vRead wRead clear
      obtain ⟨v, vFound, -, -, -, -, -, vFlag, -, vHeld⟩ := readD a aMember v' vRead
      obtain ⟨w, wFound, -, -, -, -, -, -, wLater, -⟩ := readD b bMember w' wRead
      have vClear : v.slashed = false := by rw [← vFlag]; exact clear
      rw [vHeld vClear]
      exact UInt64.le_trans (order v w vFound wFound vClear) wLater)
    (by
      rw [queueList]
      intro e member positive lands
      rw [gains e member] at positive
      exact closed e member positive lands)
  -- The potential at the pass is at most the potential at the epoch's input.
  have potentialD : inflowPotential counted d' (c.pendingConsolidations electra).data.toList ≤
      inflowPotential counted c (c.pendingConsolidations electra).data.toList := by
    refine inflowPotential_le_of_le counted _ fun e member counts unsl => ?_
    obtain ⟨v, found, exited, -⟩ := sources e member
    obtain ⟨w, wFound, effective, credentials, threshold, flag, -, -, -⟩ := cdKept _ v found exited
    have wClear : w.slashed = false := by simpa [unslashedAt, wFound] using unsl
    have vClear : v.slashed = false := by rw [← flag]; exact wClear
    refine ⟨by simp [unslashedAt, found, vClear], ?_⟩
    have balance := dLe e member counts v found vClear
    unfold pinInflowMass balanceAt
    unfold actualBalanceAt at balance
    dsimp only at balance
    simp only [found, wFound, Option.map_some, Option.getD_some, effective,
      withdrawalMaxEffectiveBalance_of_credentials credentials threshold]
    omega
  -- The stages after the pass raise no mass of a source.
  have potentialT : inflowPotential counted t (t.pendingConsolidations electra).data.toList ≤
      inflowPotential counted result.1
        ((c.pendingConsolidations electra).data.toList.drop result.2) := by
    have tQueue : (t.pendingConsolidations electra).data.toList =
        (c.pendingConsolidations electra).data.toList.drop result.2 := by
      rw [tailKept.2.1, nQueue, queueList]
    rw [tQueue]
    refine inflowPotential_le_of_le counted _ fun e member counts unsl => ?_
    have member' := List.mem_of_mem_drop member
    obtain ⟨v, found, exited, -⟩ := sources e member'
    obtain ⟨w, wFound, -, -, -, -, -, -, -⟩ := cdKept _ v found exited
    have nFound : n.validators.data[e.sourceIndex.toNat]? = some w := by
      rw [nValidators]; exact wFound
    have rFound : result.1.validators.data[e.sourceIndex.toNat]? = some w := by
      rw [resultValidators]; exact wFound
    obtain ⟨u, uFound, credentials, threshold, flag, effective⟩ := tailKept.2.2 _ w nFound
    have uClear : u.slashed = false := by simpa [unslashedAt, uFound] using unsl
    refine ⟨by simp [unslashedAt, rFound, ← flag, uClear], ?_⟩
    have balance : actualBalanceAt ⟨fork, n⟩ e.sourceIndex.toNat =
        actualBalanceAt ⟨fork, result.1⟩ e.sourceIndex.toNat := by
      simp only [actualBalanceAt, nBalances]
    have balanceT : actualBalanceAt ⟨fork, t⟩ e.sourceIndex.toNat =
        actualBalanceAt ⟨fork, n⟩ e.sourceIndex.toNat := by
      simp only [actualBalanceAt, tailKept.1]
    unfold pinInflowMass balanceAt
    unfold actualBalanceAt at balance balanceT effective
    dsimp only at balance balanceT effective
    simp only [uFound, rFound, Option.map_some, Option.getD_some,
      withdrawalMaxEffectiveBalance_of_credentials credentials threshold]
    omega
  have sums : (((c.pendingConsolidations electra).data.toList).map fun e =>
        if e.targetIndex.toNat = T then consolidationGain c (getCurrentEpoch c + 1) e else 0) =
      ((d'.pendingConsolidations electra).data.toList).map fun e =>
        if e.targetIndex.toNat = T then consolidationGain d' (getCurrentEpoch d' + 1) e else 0 := by
    rw [queueList]
    refine List.map_congr_left fun e member => ?_
    rw [gains e member]
  rw [queueList] at pass
  rw [sums, queueList]
  omega


/-! ## One block -/

/-- A list without repeats whose members all lie in another list sums to at most it. -/
theorem sum_map_le_of_nodup_subset {α : Type} (f : α → ℕ) {l1 l2 : List α} (nodup : l1.Nodup)
    (sub : ∀ x ∈ l1, x ∈ l2) : (l1.map f).sum ≤ (l2.map f).sum := by
  obtain ⟨l, perm, sublist⟩ := nodup.subperm sub
  rw [← (perm.map f).sum_eq]
  exact (sublist.map f).sum_le_sum fun _ _ => Nat.zero_le _

/-- **A block's potential.** From PQ, a block raises no potential.

Each counted entry still queued and unslashed after the block was queued before it.

Each counted source before the block has an exit and is not active in the block's epoch.

So the block raises none of its balances, and it keeps its effective balance and cap. -/
theorem processBlock_inflowPotential (pq : .pq ≤ fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (sets : AttestingSetsWellFormed s) (matched : BalancesMatch s)
    (active : LookaheadActive s) (ok : processBlock config checks engine s block = .ok t)
    (counted : ℕ → Prop) [DecidablePred counted]
    (nodup : (((t.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList).map
      (·.sourceIndex)).Nodup)
    (inherited : ∀ e ∈ (t.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
      counted e.sourceIndex.toNat → unslashedAt t e.sourceIndex.toNat = true →
        e ∈ (s.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList)
    (quiet : ∀ e ∈ (s.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
      counted e.sourceIndex.toNat → ∃ v, s.validators.data[e.sourceIndex.toNat]? = some v ∧
        v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        isActiveAt s (getCurrentEpoch s) e.sourceIndex.toNat = false) :
    inflowPotential counted t
        (t.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ≤
      inflowPotential counted s
        (s.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  -- The counted, unslashed entries after the block were queued before it.
  have entries : inflowPotential counted t (t.pendingConsolidations electra).data.toList ≤
      inflowPotential counted t (s.pendingConsolidations electra).data.toList := by
    unfold inflowPotential
    refine sum_map_le_of_nodup_subset _ ((List.Nodup.of_map _ nodup).filter _) fun e member => ?_
    obtain ⟨inQueue, keep⟩ := List.mem_filter.mp member
    simp only [Bool.and_eq_true, decide_eq_true_eq] at keep
    exact List.mem_filter.mpr ⟨inherited e inQueue keep.1 keep.2, by simpa using keep⟩
  have caps := exitedCapKept_processBlock ok
  refine entries.trans (inflowPotential_le_of_le counted _ fun e member counts unsl => ?_)
  obtain ⟨v, found, exited, inactive⟩ := quiet e member counts
  obtain ⟨w, wFound, flag, same⟩ := caps _ v found
  obtain ⟨-, effective, cap⟩ := same exited
  have wClear : w.slashed = false := by simpa [unslashedAt, wFound] using unsl
  have vClear : v.slashed = false := by
    cases h : v.slashed
    · rfl
    · rw [flag h] at wClear; cases wClear
  refine ⟨by simp [unslashedAt, found, vClear], ?_⟩
  have balance := processBlock_inactive_balance pq apart sets matched active ok inactive
  unfold pinInflowMass balanceAt
  unfold actualBalanceAt at balance
  dsimp only at balance
  simp only [found, wFound, Option.map_some, Option.getD_some, effective, cap]
  omega

end Epoch

end EthLib.Consensus.Models.Network
