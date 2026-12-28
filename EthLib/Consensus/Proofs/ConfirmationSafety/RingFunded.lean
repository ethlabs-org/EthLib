module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveLanding
public import EthLib.Consensus.Proofs.Transition.BranchLedger
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqConsolidations
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Proofs.Transition.SlashedFlags
import Batteries.Data.UInt

/-!
# Proofs: the ring's members are credited at most what the window funds

`RingFunded` bounds what the events of a tail credit the ring of a later state.

From PQ only rewards, slashings, deposits and consolidations credit a balance.

So the credits of a position split into those four sources.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The credits of a position, by source -/

/-- What the events of one source credit position `j`. -/
def creditsAtOf (source : BalanceSource) (j : Nat) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = source then creditAt j e else 0).sum

/-- An event credits one position at most its credits. -/
theorem creditAt_le_credits (j : Nat) (e : BalanceEvent preset) : creditAt j e ≤ e.credits := by
  simpa using sum_creditAt_le_credits {j} e

/-- **The credits of one source to a set of positions are at most that source's credits.** -/
theorem sum_creditsAtOf_le (source : BalanceSource) (Q : Finset Nat) :
    ∀ events : List (BalanceEvent preset),
      ∑ j ∈ Q, creditsAtOf source j events ≤ creditsOf source events
  | [] => by simp [creditsAtOf, creditsOf]
  | e :: rest => by
    have ih := sum_creditsAtOf_le source Q rest
    have head := sum_creditAt_le_credits Q e
    by_cases h : e.source = source
    · simp only [creditsAtOf, creditsOf, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
        ite_eq_left h] at ih ⊢
      omega
    · simp only [creditsAtOf, creditsOf, List.map_cons, List.sum_cons, ite_eq_right h,
        Nat.zero_add] at ih ⊢
      omega

/-- Credits of an event with credit only from four sources go to one of them. -/
theorem creditAt_le_four (j : Nat) (e : BalanceEvent preset) (bounded : e.credits ≤ e.creditLimit)
    (sources : 0 < e.creditLimit → e.source = .rewards ∨ e.source = .slashings ∨
      e.source = .deposits ∨ e.source = .consolidations) :
    creditAt j e ≤ (if e.source = .rewards then creditAt j e else 0) +
      (if e.source = .slashings then creditAt j e else 0) +
      (if e.source = .deposits then creditAt j e else 0) +
      (if e.source = .consolidations then creditAt j e else 0) := by
  have one := creditAt_le_credits j e
  rcases Nat.eq_zero_or_pos e.creditLimit with zero | positive
  · omega
  · rcases sources positive with h | h | h | h <;> simp [h]

/-- **A position's credits are its credits from rewards, slashings, deposits and consolidations.**

It holds when every event with credit has one of these four sources. -/
theorem credits_le_four (j : Nat) :
    ∀ events : List (BalanceEvent preset), (∀ e ∈ events, e.credits ≤ e.creditLimit) →
      (∀ e ∈ events, 0 < e.creditLimit → e.source = .rewards ∨ e.source = .slashings ∨
        e.source = .deposits ∨ e.source = .consolidations) →
      credits j events ≤ creditsAtOf .rewards j events + creditsAtOf .slashings j events +
        creditsAtOf .deposits j events + creditsAtOf .consolidations j events
  | [], _, _ => by simp [credits, creditsAtOf]
  | e :: rest, bounded, sources => by
    have ih := credits_le_four j rest (fun e member => bounded e (.tail _ member))
      (fun e member => sources e (.tail _ member))
    have head := creditAt_le_four j e (bounded e (.head _)) (sources e (.head _))
    simp only [credits, creditsAtOf, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The deposit credits of a position, as `depositCredits` reads them. -/
theorem creditsAtOf_deposits (j : Nat) (events : List (BalanceEvent preset)) :
    creditsAtOf .deposits j events = depositCredits j events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [creditsAtOf, depositCredits, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    by_cases h : e.source = .deposits
    · simp [h, ih]
    · simp [h, ih]

/-! ## The events of a prefix from PQ -/

/-- **From PQ, each event of a tail's replay stays within its credit limit.**

From PQ, each such event that has credit also has one of four sources. -/
theorem events_pq {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y) (px : .pq ≤ x.fork)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) :
    (∀ e ∈ events, e.credits ≤ e.creditLimit) ∧
      (∀ e ∈ events, 0 < e.creditLimit → e.source = .rewards ∨ e.source = .slashings ∨
        e.source = .deposits ∨ e.source = .consolidations) := by
  obtain ⟨found, foundOk, bounded⟩ := shared.balanceEvents_bounded tail genesis high
  rw [replayed] at foundOk
  cases foundOk
  exact ⟨fun e member => (bounded e member).1,
    Run.creditSources_pq genesis shared tail px replayed⟩

/-! ## Deposits, each key up to its own epoch -/

/-- What deposit events credit position `j`.

It counts an event only if its epoch is before `W - 1`.

A consolidation source counts its deposits only before the slot that moves it. -/
def depositCreditsBefore (W j : Nat) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e =>
    if e.source = .deposits ∧ (getCurrentEpoch e.before.state).toNat + 1 < W then creditAt j e
    else 0).sum

theorem depositCreditsBefore_append (W j : Nat) (one two : List (BalanceEvent preset)) :
    depositCreditsBefore W j (one ++ two) =
      depositCreditsBefore W j one + depositCreditsBefore W j two := by
  simp [depositCreditsBefore, List.map_append, List.sum_append]

theorem depositCreditsBefore_eq_zero {W j : Nat} {events : List (BalanceEvent preset)}
    (none : ∀ e ∈ events, e.source ≠ .deposits) : depositCreditsBefore W j events = 0 := by
  apply List.sum_eq_zero
  intro n member
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
  simp [none e inside]

/-- Events whose deposit events are all of one epoch count all or none of their deposits. -/
theorem depositCreditsBefore_of_epoch (W j E : Nat) :
    ∀ events : List (BalanceEvent preset),
      (∀ e ∈ events, e.source = .deposits → (getCurrentEpoch e.before.state).toNat = E) →
      depositCreditsBefore W j events = if E + 1 < W then creditsAtOf .deposits j events else 0
  | [], _ => by simp [depositCreditsBefore, creditsAtOf]
  | e :: rest, same => by
    have ih := depositCreditsBefore_of_epoch W j E rest fun e member => same e (.tail _ member)
    simp only [depositCreditsBefore, creditsAtOf, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases d : e.source = .deposits
    · rw [same e (.head _) d]
      by_cases w : E + 1 < W <;> simp [d, w]
    · simp [d]

/-- A run appended to a step's prefix is the prefix with the step, then the run. -/
private theorem append_snoc {x m n y z : ForkedBeaconState preset} (pre : Run config checks x m)
    (step : Step config checks m n) (rest : Run config checks n y) (last : Step config checks y z) :
    (pre.snoc step).append (rest.snoc last) = ((pre.snoc step).append rest).snoc last := rfl

open _root_.EthLib.Consensus.DirectSafety.Internal in
/-- **From PQ, a tail's deposits credit keys, each up to its own epoch, at most the deposit churn.**

Key `j` counts the deposit events of slots whose epoch plus one is below `W j`.

At each such slot that crosses an epoch, the key must not be able to withdraw by the slot's epoch.

Its credits and the carry at `y` are at most the carry at `x` and the cap per epoch. -/
theorem Run.depositCreditsBefore_le {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    {high : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (S : Finset Nat) (W : Nat → Nat)
    -- Before the bound `W j`, a position `j` of `S` cannot withdraw yet when a slot ends an epoch.
    (held : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (ok : advanceSlotAcross config checks m = .ok n) (rest : Run config checks n y),
      (pre.snoc (.slot ok)).append rest = tail → ∀ j ∈ S,
        (getCurrentEpoch m.state).toNat + 1 < W j →
        (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat →
        ∀ v, n.state.validators.data[j]? = some v →
          (getCurrentEpoch m.state).toNat < v.withdrawableEpoch.toNat) :
    -- The deposits to `S` and the carry at `y` fit the carry at `x` and one churn cap per epoch.
    ∑ j ∈ S, depositCreditsBefore (W j) j events +
        (y.state.depositBalanceToConsume (Nat.le_trans (by decide)
          (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps)))).toNat ≤
      (x.state.depositBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
          depositChurnCap config .pq := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    simp [depositCreditsBefore]
  | @snoc m z pre step ih =>
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have forkM : m.fork = .pq := fork_eq_pq_of_le pqM
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, last⟩ := replayed
    have previous := ih (by omega) priorOk fun p ok r split j member early crossed v found =>
      held p ok (r.snoc step) (by rw [append_snoc, split]) j member early crossed v found
    have selected : (getCurrentEpoch m.state).toNat ≤ high + 1 := by omega
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    simp only [depositCreditsBefore_append, Finset.sum_add_distrib]
    have reach := history.append pre
    cases step with
    | @block f s t engine signed due ok =>
      have gloas : Fork.glamsterdam ≤ f := Nat.le_trans (by decide) pqM
      have none := Step.block_balanceEvents_no_deposits_gloas gloas addedOk
      have zero : ∀ j, depositCreditsBefore (W j) j added = 0 := fun j =>
        depositCreditsBefore_eq_zero none
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have carry : blockRun.result.depositBalanceToConsume = s.depositBalanceToConsume := by
        simpa [ApplySignedBlockRun.result] using depositCarry_processBlock blockRun.processedOk
      have sameEpoch : getCurrentEpoch blockRun.result = getCurrentEpoch s := by
        simp only [getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot]
      simp only [zero, Finset.sum_const_zero, Nat.add_zero]
      dsimp only at previous ⊢
      rw [sameEpoch]
      simp only [carry]
      exact previous
    | slot ok =>
      have holds := reach.invariant genesis.invariant
      -- Every deposit event of the slot is of the slot's epoch.
      have same : ∀ e ∈ added, e.source = .deposits →
          (getCurrentEpoch e.before.state).toNat = (getCurrentEpoch m.state).toNat := by
        intro e member source
        rcases slot_deposits_pq ok pqM holds addedOk with ⟨none, -⟩ |
          ⟨_, reset, deposited, final, -, filtered, -, -, slot, -⟩
        · exact absurd source (none e member)
        · have kept : e ∈ added.filter (fun e => e.source = .deposits) :=
            List.mem_filter.mpr ⟨member, decide_eq_true source⟩
          rw [filtered, List.mem_singleton] at kept
          subst kept
          simp only [getCurrentEpoch, slot]
      have counted : ∀ j, depositCreditsBefore (W j) j added =
          if (getCurrentEpoch m.state).toNat + 1 < W j then depositCredits j added else 0 :=
        fun j => by
          rw [depositCreditsBefore_of_epoch (W j) j _ added same, creditsAtOf_deposits]
      have filtered : ∑ j ∈ S, depositCreditsBefore (W j) j added =
          ∑ j ∈ S.filter (fun j => (getCurrentEpoch m.state).toNat + 1 < W j),
            depositCredits j added := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => counted j
      obtain ⟨final, rfl, bound⟩ := slot_depositCredits_le_of_unwithdrawn genesis reach ok pqM
        addedOk delay (S.filter fun j => (getCurrentEpoch m.state).toNat + 1 < W j)
        (fun j member crossed v found =>
          held pre ok .nil rfl j (Finset.mem_filter.mp member).1
            (Finset.mem_filter.mp member).2 crossed v found)
        (Nat.le_trans (by decide) pqM)
      have capEq : depositChurnCap config m.fork = depositChurnCap config .pq := by rw [forkM]
      rw [capEq] at bound
      rw [filtered]
      dsimp only at bound mz previous ⊢
      have split : ((getCurrentEpoch final).toNat - (getCurrentEpoch x.state).toNat) *
            depositChurnCap config .pq =
          ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) *
              depositChurnCap config .pq +
            ((getCurrentEpoch final).toNat - (getCurrentEpoch m.state).toNat) *
              depositChurnCap config .pq := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega

/-! ## The ring's members are live -/

/-- A member of a state's ring is a member of the set that the state reads for its epoch. -/
theorem mem_ringOf {s : ForkedBeaconState preset} {ps : .pq ≤ s.fork} {i : Nat}
    (member : i ∈ ringOf s ps) :
    ∃ set, getAttestingSet s.state ps (getCurrentEpoch s.state) = .ok set ∧
      ∃ index ∈ set.members, index.toNat = i := by
  unfold ringOf at member
  split at member
  · rename_i set read
    obtain ⟨index, listed, rfl⟩ := Finset.mem_image.mp member
    exact ⟨set, read, index, List.mem_toFinset.mp listed, rfl⟩
  · simp at member

/-- A member of a set that a well-formed state reads is a validator active at the set's epoch. -/
theorem set_active {t : ForkedBeaconState preset} (pt : .pq ≤ t.fork)
    (sets : AttestingSetsWellFormed t.state) {e : Epoch} {set : AttestingSet preset}
    (read : getAttestingSet t.state pt e = .ok set) {index : ValidatorIndex}
    (listed : index ∈ set.members) :
    ∃ v, t.state.validators.data[index.toNat]? = some v ∧ isActiveValidator v e = true := by
  have inside := sets.inRange pt e set read index listed
  exact ⟨_, Array.getElem?_eq_getElem inside,
    sets.active pt e set read index listed _ (Array.getElem?_eq_getElem inside)⟩

/-- A member of a state's ring is a validator active at the state's epoch. -/
theorem ringOf_active {s : ForkedBeaconState preset} (ps : .pq ≤ s.fork)
    (sets : AttestingSetsWellFormed s.state) {i : Nat} (member : i ∈ ringOf s ps) :
    ∃ v, s.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch s.state) = true := by
  obtain ⟨set, read, index, listed, rfl⟩ := mem_ringOf member
  exact set_active ps sets read listed

/-! ## Consolidations, one slot at a time -/

/-- What the queue of pending consolidations at a slot's start can move, if the slot runs an epoch.

It is the effective balance of each unslashed source that can withdraw by the next epoch. -/
noncomputable def slotGains {u w : ForkedBeaconState preset} (step : Step config checks u w) :
    Nat :=
  match step with
  | .slot _ =>
    if pq : .pq ≤ u.fork then
      if (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 then
        (((u.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList).map
          fun e => consolidationGain u.state (getCurrentEpoch u.state + 1) e).sum
      else 0
    else 0
  | .block (fork := _fork) _ _ _ _ => 0

/-- The gains of a slot step, read without the match on the step. -/
theorem slotGains_slot {u w : ForkedBeaconState preset}
    -- The slot step from `u` succeeds and gives `w`.
    (ok : advanceSlotAcross config checks u = .ok w) :
    -- The gains are those of the queued consolidations if the slot from PQ ends an epoch, else 0.
    slotGains (Step.slot (checks := checks) ok) =
      if pq : .pq ≤ u.fork then
        if (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 then
          (((u.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList).map
            fun e => consolidationGain u.state (getCurrentEpoch u.state + 1) e).sum
        else 0
      else 0 := rfl

/-- Entries credit each target only its own gains, so a set of targets gets at most all of them. -/
theorem sum_targets_le (K : Finset Nat) (g : PendingConsolidation → Nat) :
    ∀ l : List PendingConsolidation,
      ∑ j ∈ K, (l.map fun e => if e.targetIndex.toNat = j then g e else 0).sum ≤ (l.map g).sum
  | [] => by simp
  | e :: rest => by
    have ih := sum_targets_le K g rest
    have one : ∑ j ∈ K, (if e.targetIndex.toNat = j then g e else 0) ≤ g e := by
      rw [Finset.sum_ite_eq]
      split <;> omega
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    omega

/-- **From PQ, a slot's consolidation events credit any positions at most the slot's gains.** -/
theorem slot_consolidations_le {g m n : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g m)
    (ok : advanceSlotAcross config checks m = .ok n) (pq : .pq ≤ m.fork)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) {events : List (BalanceEvent preset)}
    (replayed : (Step.slot ok).balanceEvents = .ok events) (K : Finset Nat) :
    ∑ j ∈ K, consolidationCreditsAt j events ≤ slotGains (Step.slot (checks := checks) ok) := by
  have each : ∀ j,
      consolidationCreditsAt j events ≤ (Step.slot (checks := checks) ok).pinInflow j :=
    fun j => PinMove.slot_landings_le genesis history ok pq delay delays replayed j
  refine (Finset.sum_le_sum fun j _ => each j).trans ?_
  unfold Step.pinInflow slotGains
  simp only [pq, ↓reduceDIte]
  split
  · exact sum_targets_le K _ _
  · simp

/-- The gains of a run's slots, summed. -/
noncomputable def _root_.EthLib.Consensus.Run.gains {x y : ForkedBeaconState preset} :
    Run config checks x y → Nat
  | .nil => 0
  | .snoc pre step => pre.gains + slotGains step

theorem consolidationCreditsAt_append (j : Nat) (one two : List (BalanceEvent preset)) :
    consolidationCreditsAt j (one ++ two) =
      consolidationCreditsAt j one + consolidationCreditsAt j two := by
  simp [consolidationCreditsAt, List.filter_append, List.map_append, List.sum_append]

/-- **From PQ, a tail's consolidation events credit any positions at most its slots' gains.** -/
theorem Run.consolidations_le_gains {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    (K : Finset Nat) :
    -- The consolidation credits of `K` are at most the gains of the tail.
    ∑ j ∈ K, consolidationCreditsAt j events ≤ tail.gains := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    simp [consolidationCreditsAt]
  | @snoc m z pre step ih =>
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, last⟩ := replayed
    have previous := ih priorOk
    split at last
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      simp only [consolidationCreditsAt_append, Finset.sum_add_distrib, Run.gains]
      have now : ∑ j ∈ K, consolidationCreditsAt j added ≤ slotGains step := by
        cases step with
        | block engine signed due ok =>
          have none := Step.block_balanceEvents_no_consolidations addedOk
          have zero : ∀ j, consolidationCreditsAt j added = 0 := fun j => by
            unfold consolidationCreditsAt
            rw [List.filter_eq_nil_iff.mpr fun e member same =>
              none e member (of_decide_eq_true same)]
            rfl
          simp [zero]
        | slot ok =>
          exact slot_consolidations_le genesis (history.append pre) ok pqM delay delays addedOk K
      omega
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      simp only [Run.gains]
      omega

/-! ## Withdrawable epochs along a run -/

/-- **From PQ, a run keeps the withdrawable epoch of each validator with an assigned exit.**

The epoch only rises.

A validator unslashed at the end was unslashed at the start, with the same withdrawable epoch. -/
theorem _root_.EthLib.Consensus.Run.withdrawableKept_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) :
    ∀ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      ∃ w, y.state.validators.data[i]? = some w ∧ v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
        (w.slashed = false → v.slashed = false ∧ w.withdrawableEpoch = v.withdrawableEpoch) := by
  induction run with
  | nil => exact fun i v found _ => ⟨v, found, UInt64.le_refl _, fun unslashed => ⟨unslashed, rfl⟩⟩
  | @snoc m z pre step ih =>
    intro i v found assigned
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨w, middle, bound, exact⟩ := ih i v found assigned
    -- The exit stays assigned along the run.
    obtain ⟨w', middle', kept⟩ :=
      (pre.registryLifecycle_of_pq (Nat.le_trans (by decide) pq)).validators i v found
    have same : w' = w := Option.some.inj (middle'.symm.trans middle)
    subst w'
    have assignedW : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      rw [kept.exitEpoch assigned]
      exact assigned
    obtain ⟨u, final, bound', exact'⟩ : ∃ u, z.state.validators.data[i]? = some u ∧
        w.withdrawableEpoch ≤ u.withdrawableEpoch ∧
        (u.slashed = false → w.slashed = false ∧ u.withdrawableEpoch = w.withdrawableEpoch) := by
      cases step with
      | slot ok => exact Step.slot_withdrawalKept ok pqM i w middle assignedW
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        obtain ⟨lives, life, persist⟩ := livesStep_processBlock blockRun.processedOk
        obtain ⟨u, read, -⟩ := life.validators i w middle
        obtain ⟨le, moved⟩ := lives.withdrawableKept i w u middle read assignedW
        refine ⟨u, read, le, fun unslashed => ⟨?_, ?_⟩⟩
        · cases hw : w.slashed
          · rfl
          · obtain ⟨u', read', slashed⟩ := persist i w middle hw
            have : u' = u := Option.some.inj (read'.symm.trans read)
            subst this
            rw [slashed] at unslashed
            cases unslashed
        · rcases moved with slashed | eq
          · rw [slashed] at unslashed
            cases unslashed
          · exact eq
    refine ⟨u, final, UInt64.le_trans bound bound', fun unslashed => ?_⟩
    obtain ⟨between, later⟩ := exact' unslashed
    obtain ⟨first, earlier⟩ := exact between
    exact ⟨first, later.trans earlier⟩

/-! ## The consolidation ledger of a run, read on each prefix -/

/-- A step of a one-step run is the last step of any run that ends with it. -/
private theorem contains_single {x m z : ForkedBeaconState preset} {pre : Run config checks x m}
    {step : Step config checks m z} {u w : ForkedBeaconState preset}
    {other : Step config checks u w}
    (contained : ((Run.nil (first := m)).snoc step).Contains other) :
    (pre.snoc step).Contains other := by
  cases contained with
  | last => exact .last pre step
  | earlier member => cases member

/-- **From PQ, a run's consolidation calls, with each prefix's bookings.**

It is `Run.consolidationQueue_pq_booked` with one list of calls for the whole run.

Each prefix ends with the queue at `x` and the first `k` entries the run appends, less a prefix.

Each of those `k` calls books its source within that prefix. -/
theorem Run.consLedger {x : ForkedBeaconState preset}
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    (cap : Nat) {m : ForkedBeaconState preset} (r : Run config checks x m)
    -- Every consolidation churn limit that a step of the run reads is at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      r.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- There are entries `removed` and `added`, and calls `cons`.
    ∃ (removed added : List PendingConsolidation)
      (cons : List (IndexedDepartureCall preset config)),
      -- The queue of `m` is what is left of the queue of `x` and `added`.
      removed ++ (m.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps r.chainSteps))).data.toList =
        (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++ added ∧
      -- The calls are those of the added entries, in order.
      cons.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
      -- The calls take the consolidation churn of `x` to that of `m`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (x.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (cons.map (·.call))
        (m.state.earliestConsolidationEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps r.chainSteps)))
        (m.state.consolidationBalanceToConsume (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps r.chainSteps))) ∧
      -- Each call starts after the epoch of `x` and the lookahead.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        cons ∧
      -- Each call reads a churn of at most `cap`.
      (∀ called ∈ cons, called.call.rate.toNat ≤ cap) ∧
      -- Each assigned call epoch is the exit of its validator at `m`, and the delay fits after it.
      (∀ called ∈ cons, ∀ i, called.index = some i →
        (called.call.epoch ≠ FAR_FUTURE_EPOCH →
          ∃ w, m.state.validators.data[i]? = some w ∧ w.exitEpoch = called.call.epoch) ∧
        called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) ∧
      -- The calls are at most the request limit for each block of the run.
      cons.length ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * r.blockCount ∧
      -- A step of the run books each call.
      (∀ (p : Nat) (called : IndexedDepartureCall preset config), cons[p]? = some called →
        ∀ i, called.index = some i →
        ∃ (a b : ForkedBeaconState preset) (pre : Run config checks x a)
          (step : Step config checks a b) (rest : Run config checks b m),
          (pre.snoc step).append rest = r ∧
            -- The call's amount is the effective balance after the step.
            ((∃ v, b.state.validators.data[i]? = some v ∧
                v.effectiveBalance.toNat = called.call.amount.toNat) ∧
              -- The validator has no exit epoch before the step.
              ∀ v, a.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH)) ∧
      -- Take a split of the run at a state `u`.
      ∀ {u : ForkedBeaconState preset} (first : Run config checks x u)
        (second : Run config checks u m), first.append second = r →
        -- The first `k` calls are booked by `u`.
        ∃ k ≤ cons.length, ∃ removedFirst : List PendingConsolidation,
          -- The queue of `u` is what is left of the queue of `x` and the first `k` added entries.
          removedFirst ++ (u.state.pendingConsolidations (Nat.le_trans
              (Nat.le_trans (by decide) pq) (fork_le_of_chainSteps first.chainSteps))).data.toList =
            (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++
              added.take k ∧
          -- `k` is at most the request limit for each block up to `u`.
          k ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * first.blockCount ∧
          -- The other calls start after the epoch of `u` and the lookahead.
          DepartureCallsFrom ((getCurrentEpoch u.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
            (cons.drop k) ∧
          -- A step before `u` books each of the first `k` calls, as above.
          ∀ p < k, ∀ called : IndexedDepartureCall preset config, cons[p]? = some called →
            ∀ i, called.index = some i →
            ∃ (a b : ForkedBeaconState preset) (pre : Run config checks x a)
              (step : Step config checks a b) (mid : Run config checks b u),
              (pre.snoc step).append mid = first ∧
                ((∃ v, b.state.validators.data[i]? = some v ∧
                    v.effectiveBalance.toNat = called.call.amount.toNat) ∧
                  ∀ v, a.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH) := by
  induction r with
  | nil =>
    refine ⟨[], [], [], by simp, rfl, .nil _ _, (fun _ member => by cases member),
      (fun _ member => by cases member), (fun _ member => by cases member), by simp,
      (fun p called found => by simp at found), ?_⟩
    intro u first second split
    refine ⟨0, Nat.le_refl _, [], ?_, Nat.zero_le _, (fun _ member => by simp at member),
      fun p small => absurd small (Nat.not_lt_zero _)⟩
    cases second with
    | nil => simp
    | snoc second last => simp [Run.append] at split
  | @snoc mid m pre step ih =>
    have pqMid : .pq ≤ mid.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨removedP, addedP, consP, queueP, indexP, traceP, fromP, ratesP, exitP, countP,
      bookP, prefixP⟩ := ih (fun step' contained => rates step' (.earlier contained step))
    obtain ⟨removedS, addedS, consS, queueS, indexS, traceS, fromS, ratesS, countS, bookedS⟩ :=
      Run.consolidationQueue_pq_booked ((Run.nil (first := mid)).snoc step) pqMid cap
        (fun step' contained => rates step' (contains_single contained))
    have stepLife := ((Run.nil (first := mid)).snoc step).registryLifecycle_of_pq
      (Nat.le_trans (by decide) pqMid)
    have toMid := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    -- The bookings of the whole run: the prefix's, then the last step's.
    have books : ∀ (p : Nat) (called : IndexedDepartureCall preset config),
        (consP ++ consS)[p]? = some called → ∀ i, called.index = some i →
        ∃ (a b : ForkedBeaconState preset) (pre' : Run config checks x a)
          (step' : Step config checks a b) (rest : Run config checks b m),
          (pre'.snoc step').append rest = pre.snoc step ∧
            ((∃ v, b.state.validators.data[i]? = some v ∧
                v.effectiveBalance.toNat = called.call.amount.toNat) ∧
              ∀ v, a.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH) := by
      intro p called found i named
      by_cases early : p < consP.length
      · rw [List.getElem?_append_left early] at found
        obtain ⟨a, b, pre', step', rest, split, amount⟩ := bookP p called found i named
        exact ⟨a, b, pre', step', rest.snoc step, congrArg (fun run => run.snoc step) split,
          amount⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_lt early)] at found
        obtain ⟨⟨a, b, pre', step', rest, split, amount⟩, -, -⟩ :=
          bookedS called (List.mem_of_getElem? found) i named
        refine ⟨a, b, pre.append pre', step', rest, ?_, amount⟩
        calc ((pre.append pre').snoc step').append rest
            = (pre.append (pre'.snoc step')).append rest := rfl
          _ = pre.append ((pre'.snoc step').append rest) := (Run.append_assoc _ _ _).symm
          _ = pre.append ((Run.nil (first := mid)).snoc step) := by rw [split]
          _ = pre.snoc step := rfl
    have whole : (removedP ++ removedS) ++ (m.state.pendingConsolidations
          (Nat.le_trans (Nat.le_trans (by decide) pq)
            (fork_le_of_chainSteps (pre.snoc step).chainSteps))).data.toList =
        (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++
          (addedP ++ addedS) := by
      rw [List.append_assoc, queueS, ← List.append_assoc, queueP, List.append_assoc]
    -- The blocks of the run are those of its prefix and of its last step.
    have blocks : (pre.snoc step).blockCount =
        pre.blockCount + ((Run.nil (first := mid)).snoc step).blockCount := by
      cases step <;> rfl
    have count : (consP ++ consS).length ≤
        preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * (pre.snoc step).blockCount := by
      rw [List.length_append, blocks, Nat.mul_add]
      omega
    refine ⟨removedP ++ removedS, addedP ++ addedS, consP ++ consS, whole, ?_, ?_, ?_, ?_, ?_,
      count, books, ?_⟩
    · rw [List.map_append, List.map_append, indexP, indexS]
    · simpa only [List.map_append] using traceP.append traceS
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact fromP called member
      · have bound := fromS called member
        omega
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact ratesP called member
      · exact ratesS called member
    · intro called member i named
      rcases List.mem_append.mp member with member | member
      · obtain ⟨exit, fits⟩ := exitP called member i named
        refine ⟨fun far => ?_, fits⟩
        obtain ⟨w, found, same⟩ := exit far
        obtain ⟨later, read, kept⟩ := stepLife.validators i w found
        exact ⟨later, read, (kept.exitEpoch (by rw [same]; exact far)).trans same⟩
      · obtain ⟨-, exit, fits⟩ := bookedS called member i named
        exact ⟨exit, fits⟩
    · intro u first second split
      cases second with
      | nil =>
        simp only [Run.append] at split
        subst split
        refine ⟨(consP ++ consS).length, Nat.le_refl _, removedP ++ removedS, ?_, count,
          (fun _ member => by simp at member), ?_⟩
        · have lengths : (consP ++ consS).length = (addedP ++ addedS).length := by
            have := congrArg List.length (show (consP ++ consS).map (·.index) =
              (addedP ++ addedS).map (fun c => some c.sourceIndex.toNat) by
                rw [List.map_append, List.map_append, indexP, indexS])
            simpa using this
          rw [lengths, List.take_length]
          exact whole
        · intro p _ called found i named
          exact books p called found i named
      | snoc second last =>
        simp only [Run.append, Run.snoc.injEq] at split
        obtain ⟨rfl, joined, -⟩ := split
        obtain ⟨k, small, removedFirst, queueFirst, countFirst, fromFirst, booksFirst⟩ :=
          prefixP first second (eq_of_heq joined)
        have toEnd := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps second.chainSteps)
        refine ⟨k, Nat.le_trans small (by simp), removedFirst, ?_, countFirst, ?_, ?_⟩
        · have lengths : consP.length = addedP.length := by
            simpa using congrArg List.length indexP
          rw [List.take_append_of_le_length (by omega)]
          exact queueFirst
        · rw [List.drop_append_of_le_length small]
          intro called member
          rcases List.mem_append.mp member with member | member
          · exact fromFirst called member
          · have bound := fromS called member
            omega
        · intro p below called found i named
          rw [List.getElem?_append_left (by omega)] at found
          exact booksFirst p below called found i named

/-! ## Each consolidation source gains in one slot at most -/

/-- A positive gain is the effective balance of an unslashed source that can withdraw. -/
theorem gain_pos {f : Fork} {s : BeaconState preset f} {next : Epoch} {e : PendingConsolidation}
    (positive : 0 < consolidationGain s next e) :
    ∃ w, s.validators.data[e.sourceIndex.toNat]? = some w ∧ w.slashed = false ∧
      w.withdrawableEpoch ≤ next ∧ consolidationGain s next e = w.effectiveBalance.toNat := by
  unfold consolidationGain at positive ⊢
  split at positive
  · rename_i w read
    simp only [read]
    split at positive
    · rename_i ready
      simp only [ready, and_self, ↓reduceIte]
      exact ⟨w, rfl, ready.1, ready.2, rfl⟩
    · simp at positive
  · simp at positive

/-- A slot step that ends an epoch moves the epoch on by one. -/
theorem crossing_epoch {u n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks u = .ok n)
    (cross : (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0) :
    (getCurrentEpoch n.state).toNat = (getCurrentEpoch u.state).toNat + 1 := by
  apply advanceSlotAcross_epoch_of_lastSlot ok
  have next := (advanceSlotAcross_cases ok).1
  have bound := n.state.slot.toNat_lt
  have succ : (u.state.slot + 1).toNat = u.state.slot.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    omega
  have value := congrArg UInt64.toNat cross
  rw [UInt64.toNat_mod, succ] at value
  simpa using value

/-- Source `j` gains at a slot of `r` when two things hold.

The slot ends an epoch.

The entry of `j` in the queue at the slot's start can move. -/
def SourceGains {x m : ForkedBeaconState preset} (r : Run config checks x m) (j : Nat) : Prop :=
  ∃ (u n : ForkedBeaconState preset) (first : Run config checks x u)
    (ok : advanceSlotAcross config checks u = .ok n) (second : Run config checks n m),
    (first.snoc (.slot ok)).append second = r ∧
    ∃ pq : .pq ≤ u.fork, (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 ∧
      ∃ e ∈ (u.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
        e.sourceIndex.toNat = j ∧ 0 < consolidationGain u.state (getCurrentEpoch u.state + 1) e

/-- **A source that gained at an earlier slot cannot gain again.**

Its withdrawable epoch stays, so it is at most the epoch after that slot's.

Every queued source can withdraw only after the current epoch. -/
theorem gains_once {g x mid : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (pre : Run config checks x mid)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    {j : Nat}
    -- The source `j` already gained at a slot of the run to `mid`.
    (before : SourceGains pre j)
    {e : PendingConsolidation}
    -- `e` is in the consolidation queue of `mid`.
    (member : e ∈ (mid.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
      (fork_le_of_chainSteps pre.chainSteps))).data.toList)
    -- The source of `e` is `j`.
    (named : e.sourceIndex.toNat = j)
    -- The next epoch step from `mid` moves a balance for `e`.
    (positive : 0 < consolidationGain mid.state (getCurrentEpoch mid.state + 1) e) :
    -- That is impossible.
    False := by
  obtain ⟨u, n, first, ok, second, split, pqU, cross, e', member', named', positive'⟩ := before
  obtain ⟨v, read, -, ready, -⟩ := gain_pos positive'
  obtain ⟨w, readMid, unslashed, -, -⟩ := gain_pos positive
  -- The source has an assigned exit at the earlier slot, since it is queued there.
  obtain ⟨v', read', -, -, assigned⟩ := ((history.append first).pendingConsolidation_invariant
    genesis (Nat.le_trans (by decide) pqU) delay (fun _ => delays)).2 e' member'
  have sameV : v' = v := Option.some.inj (read'.symm.trans read)
  rw [sameV] at assigned
  -- Its withdrawable epoch is the same at `mid`, where it is unslashed.
  have between : Run config checks u mid := ((Run.nil (first := u)).snoc (.slot ok)).append second
  rw [named'] at read
  rw [named] at readMid
  obtain ⟨w', readMid', -, kept⟩ := between.withdrawableKept_pq pqU j v read assigned
  have sameW : w' = w := Option.some.inj (readMid'.symm.trans readMid)
  rw [sameW] at kept
  obtain ⟨-, same⟩ := kept unslashed
  -- At `mid` every queued source withdraws after the current epoch.
  have ordered := (((history.append pre).pendingConsolidationsOrdered genesis delay
    (fun _ => delays.delay)).2 (Nat.le_trans (Nat.le_trans (by decide) pq)
      (fork_le_of_chainSteps pre.chainSteps))).2.1 e member w (by rw [named]; exact readMid)
  have late := ordered.2.2
  -- The earlier slot ends an epoch, which `mid` has reached.
  have stepped := crossing_epoch ok cross
  have reached := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps second.chainSteps)
  have readyNat := UInt64.le_iff_toNat_le.mp ready
  have bound := (getCurrentEpoch n.state).toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at readyNat
  rw [same] at late
  omega

/-- A queue's gains are at most a bound on each gaining source, summed over those sources. -/
theorem sum_gains_le (gain : PendingConsolidation → Nat) (B : Nat → Nat) :
    ∀ l : List PendingConsolidation, (l.map (·.sourceIndex.toNat)).Nodup →
      (∀ e ∈ l, 0 < gain e → gain e ≤ B e.sourceIndex.toNat) →
      (l.map gain).sum ≤
        ∑ j ∈ ((l.filter fun e => 0 < gain e).map (·.sourceIndex.toNat)).toFinset, B j
  | [], _, _ => by simp
  | e :: rest, nodup, bound => by
    have ih := sum_gains_le gain B rest (List.nodup_cons.mp nodup).2
      (fun e' member => bound e' (.tail _ member))
    have fresh := (List.nodup_cons.mp nodup).1
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases positive : 0 < gain e
    · simp only [positive, decide_true, ↓reduceIte, List.map_cons, List.toFinset_cons]
      have outside : e.sourceIndex.toNat ∉
          ((rest.filter fun e => 0 < gain e).map (·.sourceIndex.toNat)).toFinset := by
        intro inside
        apply fresh
        obtain ⟨e', member, same⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
        exact List.mem_map.mpr ⟨e', (List.mem_filter.mp member).1, same⟩
      rw [Finset.sum_insert outside]
      have := bound e (.head _) positive
      omega
    · simp only [positive, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

open Classical in
/-- **A run's gains are at most a bound on each gaining source, summed over those sources.**

Each source gains in one slot at most (`gains_once`), and each queue names it once. -/
theorem Run.gains_le_sources {g x m : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (r : Run config checks x m)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    (B : Nat → Nat)
    -- `B` bounds what each entry moves at every slot of the run that ends an epoch.
    (bound : ∀ {u n : ForkedBeaconState preset} (first : Run config checks x u)
      (ok : advanceSlotAcross config checks u = .ok n) (second : Run config checks n m),
      (first.snoc (.slot ok)).append second = r → ∀ (pqU : .pq ≤ u.fork),
        (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
        ∀ e ∈ (u.state.pendingConsolidations (Nat.le_trans (by decide) pqU)).data.toList,
          0 < consolidationGain u.state (getCurrentEpoch u.state + 1) e →
          consolidationGain u.state (getCurrentEpoch u.state + 1) e ≤ B e.sourceIndex.toNat) :
    -- The gains of the run are at most the sum of `B` over the sources that gained.
    r.gains ≤
      ∑ j ∈ (Finset.range m.state.validators.data.size).filter (SourceGains r), B j := by
  induction r with
  | nil => exact Nat.zero_le _
  | @snoc mid z pre step ih =>
    have previous := ih fun first ok second split pqU cross e member positive =>
      bound first ok (second.snoc step) (congrArg (fun run => run.snoc step) split) pqU cross e
        member positive
    have grows := registryGrows_of_chainSteps ((Run.nil (first := mid)).snoc step).chainSteps
    -- The earlier sources stay gaining sources of the longer run.
    have older : (Finset.range mid.state.validators.data.size).filter (SourceGains pre) ⊆
        (Finset.range z.state.validators.data.size).filter (SourceGains (pre.snoc step)) := by
      intro j member
      obtain ⟨inside, gained⟩ := Finset.mem_filter.mp member
      obtain ⟨u, n, first, ok, second, split, rest⟩ := gained
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_of_lt_of_le (Finset.mem_range.mp inside) grows), u, n, first, ok, second.snoc step,
        congrArg (fun run => run.snoc step) split, rest⟩
    simp only [Run.gains]
    cases step with
    | block engine signed due ok =>
      simp only [slotGains, Nat.add_zero]
      exact previous.trans (Finset.sum_le_sum_of_subset older)
    | slot ok =>
      rw [slotGains_slot]
      split
      · rename_i pqMid
        split
        · rename_i cross
          have invariant := ((history.append pre).pendingConsolidation_invariant genesis
            (Nat.le_trans (by decide) pqMid) delay (fun _ => delays))
          set queue := (mid.state.pendingConsolidations
            (Nat.le_trans (by decide) pqMid)).data.toList
          have nodup : (queue.map (·.sourceIndex.toNat)).Nodup := by
            have mapped := List.Nodup.map (f := UInt64.toNat)
              (fun _ _ same => UInt64.toNat_inj.mp same) invariant.1
            simpa [List.map_map, Function.comp_def] using mapped
          have now := sum_gains_le (fun e => consolidationGain mid.state
            (getCurrentEpoch mid.state + 1) e) B queue nodup
            (fun e member positive => bound pre ok .nil rfl pqMid cross e member positive)
          set fresh := ((queue.filter fun e => 0 < consolidationGain mid.state
            (getCurrentEpoch mid.state + 1) e).map (·.sourceIndex.toNat)).toFinset
          -- The sources gaining now gained at no earlier slot.
          have apart : Disjoint ((Finset.range mid.state.validators.data.size).filter
              (SourceGains pre)) fresh := by
            rw [Finset.disjoint_left]
            intro j earlier now
            obtain ⟨e, member, named⟩ := List.mem_map.mp (List.mem_toFinset.mp now)
            obtain ⟨inQueue, positive⟩ := List.mem_filter.mp member
            exact gains_once genesis history pre pq delay delays
              (Finset.mem_filter.mp earlier).2 inQueue named (of_decide_eq_true positive)
          have newer : fresh ⊆
              (Finset.range z.state.validators.data.size).filter (SourceGains (pre.snoc
                (.slot ok))) := by
            intro j now
            obtain ⟨e, member, named⟩ := List.mem_map.mp (List.mem_toFinset.mp now)
            obtain ⟨inQueue, positive⟩ := List.mem_filter.mp member
            obtain ⟨w, read, -, -, -⟩ := gain_pos (of_decide_eq_true positive)
            have inside := (Array.getElem?_eq_some_iff.mp read).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), mid, z, pre, ok, .nil,
              rfl, pqMid, cross, e, inQueue, named, of_decide_eq_true positive⟩
          have whole := Finset.sum_le_sum_of_subset (f := B)
            (Finset.union_subset older newer)
          rw [Finset.sum_union apart] at whole
          omega
        · simp only [Nat.add_zero]
          exact previous.trans (Finset.sum_le_sum_of_subset older)
      · simp only [Nat.add_zero]
        exact previous.trans (Finset.sum_le_sum_of_subset older)

/-! ## A withdrawable validator keeps its withdrawable epoch -/

/-- The withdrawable epoch at a registry position, or the far future past the end. -/
def withdrawableAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  ((s.state.validators.data[i]?).map (·.withdrawableEpoch.toNat)).getD FAR_FUTURE_EPOCH.toNat

open _root_.EthLib.Consensus.Internal in
/-- **From PQ, a validator that can withdraw at a run state keeps its withdrawable epoch.**

It has an exit, so its epoch only rises, and only for a newly slashed validator.

A validator that can withdraw is never newly slashed. -/
theorem withdrawable_frozen {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (run : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {i : Nat}
    -- The position `i` is in the registry of `x`.
    (inside : i < x.state.validators.data.size)
    -- The validator at `i` can withdraw at `x`.
    (ready : withdrawableAt x i ≤ (getCurrentEpoch x.state).toNat) :
    -- Its withdrawable epoch is the same at `y`.
    withdrawableAt y i = withdrawableAt x i := by
  obtain ⟨v, found⟩ : ∃ v, x.state.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  simp only [withdrawableAt, found, Option.map_some, Option.getD_some] at ready ⊢
  have holds := history.invariant genesis.invariant
  -- The validator has an exit, since its withdrawable epoch is not the far future.
  have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    have := history.withdrawable_far_of_exit_far genesis v (Array.mem_of_getElem? found) far
    rw [this] at ready
    -- The current epoch stays below the far future.
    have below := getCurrentEpoch_succ_lt_farFuture twoSlots x.state
    omega
  have exitLe := UInt64.le_iff_toNat_le.mp (holds.exitsOrdered v (Array.mem_of_getElem? found))
  obtain ⟨w, read, le, kept⟩ := run.withdrawableKept_pq pq i v found assigned
  simp only [read, Option.map_some, Option.getD_some]
  cases hw : w.slashed
  · exact congrArg UInt64.toNat (kept hw).2
  · cases hv : v.slashed
    · -- A newly slashed validator could not withdraw at the start.
      have late := run.newly_slashed_initial_exited_unwithdrawable caps (fun _ => delay) i v w
        found read hv hw (UInt64.le_iff_toNat_le.mpr (by omega))
      have := UInt64.lt_iff_toNat_lt.mp late
      omega
    · exact congrArg UInt64.toNat
        (run.slashed_withdrawable_eq_of_assigned caps i v w found read hv assigned).2

/-! ## What a source rises by after its booking -/

/-- The replay of two runs one after the other is the two replays one after the other. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_append {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (rest : Run config checks m y) (high : Nat)
    {one two : List (BalanceEvent preset)} (first : pre.balanceEvents high = .ok one)
    (second : rest.balanceEvents high = .ok two) :
    (pre.append rest).balanceEvents high = .ok (one ++ two) := by
  induction rest generalizing two with
  | nil =>
    simp only [Run.balanceEvents, pure, Except.pure, Except.ok.injEq] at second
    subst second
    simpa [Run.append] using first
  | @snoc mid last rest step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at second
    obtain ⟨prior, priorOk, added⟩ := second
    have whole := ih priorOk
    split at added
    · rename_i selected
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at added
      obtain ⟨events, eventsOk, rfl⟩ := added
      simp [Run.balanceEvents, Run.append, whole, selected, eventsOk, bind, Except.bind, pure,
        Except.pure]
    · rename_i selected
      simp only [pure, Except.pure, Except.ok.injEq] at added
      subst added
      simp [Run.balanceEvents, Run.append, whole, selected, bind, Except.bind, pure, Except.pure]

/-- **From PQ, the rise of a position's effective balance after an intermediate state is bounded.**

The rise is at most its credits, one band and its opening surplus.

The credits are those of the run up to the intermediate state and those after it. -/
theorem effective_rise {x a u : ForkedBeaconState preset} (pre : Run config checks x a)
    (tail : Run config checks a u)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    {high : Nat}
    -- The epoch of `u` is at most `high + 1`.
    (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {one two : List (BalanceEvent preset)}
    -- The balance events up to `a` are `one`.
    (first : pre.balanceEvents high = .ok one)
    -- The balance events after `a` are `two`.
    (second : tail.balanceEvents high = .ok two)
    {i : Nat}
    -- The position `i` is in the registry of `x`.
    (inside : i < x.state.validators.data.size) :
    -- The effective balance at `u` fits that at `a`, the credits, one band and the surplus at `x`.
    effectiveAt u i ≤ effectiveAt a i + credits i one + credits i two + preset.upwardBand +
      surplus preset (pointAt x i) := by
  have pqA : .pq ≤ a.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have toU := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have insideA := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
  obtain ⟨a₁, le₁, path₁⟩ := run_balancePath pre pq (by omega) first i inside
  obtain ⟨a₂, le₂, path₂⟩ := run_balancePath tail pqA cover second i insideA
  have rise := rise_from_any_start bands path₁ path₂
  simp only [pointAt] at rise ⊢
  omega

/-! ## Deposit events come from epochs before the end of a run -/

/-- **From PQ, each deposit event of a run is of an epoch before the run's end.**

A slot records its deposits only when it ends an epoch, at that epoch. -/
theorem Run.deposit_epochs {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (r : Run config checks x u) (pq : .pq ≤ x.fork) {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : r.balanceEvents high = .ok events) :
    ∀ e ∈ events, e.source = .deposits →
      (getCurrentEpoch e.before.state).toNat + 1 ≤ (getCurrentEpoch u.state).toNat := by
  induction r generalizing events with
  | nil =>
    cases replayed
    intro e member
    cases member
  | @snoc m z pre step ih =>
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, last⟩ := replayed
    have earlier : ∀ e ∈ prior, e.source = .deposits →
        (getCurrentEpoch e.before.state).toNat + 1 ≤ (getCurrentEpoch z.state).toNat :=
      fun e member source => Nat.le_trans (ih priorOk e member source) mz
    split at last
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      intro e member source
      rcases List.mem_append.mp member with old | new
      · exact earlier e old source
      cases step with
      | @block f s t engine signed due ok =>
        exact absurd source (Step.block_balanceEvents_no_deposits_gloas
          (Nat.le_trans (by decide) pqM) addedOk e new)
      | slot ok =>
        have holds := (history.append pre).invariant genesis.invariant
        rcases slot_deposits_pq ok pqM holds addedOk with ⟨none, -⟩ |
          ⟨_, reset, deposited, final, -, filtered, -, -, slot, -⟩
        · exact absurd source (none e new)
        have kept : e ∈ added.filter (fun e => e.source = .deposits) :=
          List.mem_filter.mpr ⟨new, decide_eq_true source⟩
        rw [filtered, List.mem_singleton] at kept
        subst kept
        rcases slot_events_pq ok pqM addedOk with empty | ⟨_, _, _, _, _, next⟩
        · subst empty
          cases new
        · simp only [epochAt] at next
          simp only [getCurrentEpoch, slot]
          simp only [getCurrentEpoch] at next
          omega
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact earlier

/-- Deposit credits counted before a cutoff that every deposit event meets are all of them. -/
theorem depositCreditsBefore_eq_of_all (W j : Nat) :
    ∀ events : List (BalanceEvent preset),
      (∀ e ∈ events, e.source = .deposits → (getCurrentEpoch e.before.state).toNat + 1 < W) →
      depositCreditsBefore W j events = creditsAtOf .deposits j events
  | [], _ => by simp [depositCreditsBefore, creditsAtOf]
  | e :: rest, all => by
    have ih := depositCreditsBefore_eq_of_all W j rest fun e member => all e (.tail _ member)
    simp only [depositCreditsBefore, creditsAtOf, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases d : e.source = .deposits
    · simp [d, all e (.head _) d]
    · simp [d]

/-- Counted before a cutoff, the deposit credits of a list are at most those of a longer one. -/
theorem depositCreditsBefore_le_of_prefix (W j : Nat) {one two : List (BalanceEvent preset)}
    (prefix_ : one <+: two) : depositCreditsBefore W j one ≤ depositCreditsBefore W j two := by
  obtain ⟨rest, rfl⟩ := prefix_
  rw [depositCreditsBefore_append]
  exact Nat.le_add_right _ _

/-! ## A source that gains has left the active set -/

/-- **From PQ, a source that can move at a slot has exited by that slot's epoch.**

This holds at every later state.

Its exit is at least the withdrawal delay before its withdrawable epoch.

That withdrawable epoch is at most the next epoch, so the exit is at most the slot's epoch.

An assigned exit stays. -/
theorem gainer_exited {g u z : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g u)
    -- The state `u` is at PQ or later.
    (pq : .pq ≤ u.fork)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    (rest : Run config checks u z) {e : PendingConsolidation}
    -- `e` is in the consolidation queue of `u`.
    (member : e ∈ (u.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList)
    -- The next epoch step from `u` moves a balance for `e`.
    (positive : 0 < consolidationGain u.state (getCurrentEpoch u.state + 1) e)
    {v : Validator}
    -- The source of `e` is the validator `v` at `z`.
    (found : z.state.validators.data[e.sourceIndex.toNat]? = some v) :
    -- It exited by the epoch of `u`.
    v.exitEpoch.toNat ≤ (getCurrentEpoch u.state).toNat := by
  obtain ⟨w, read, -, ready, -⟩ := gain_pos positive
  obtain ⟨w', read', -, delayed, assigned⟩ := (history.pendingConsolidation_invariant genesis
    (Nat.le_trans (by decide) pq) delay (fun _ => delays)).2 e member
  have same : w' = w := Option.some.inj (read'.symm.trans read)
  rw [same] at delayed assigned
  obtain ⟨later, readZ, kept⟩ :=
    (rest.registryLifecycle_of_pq (Nat.le_trans (by decide) pq)).validators _ w read
  have sameV : later = v := Option.some.inj (readZ.symm.trans found)
  rw [sameV] at kept
  have exitEq := kept.exitEpoch assigned
  -- The withdrawable epoch is at most the slot's epoch plus one.
  have readyNat : w.withdrawableEpoch.toNat ≤ (getCurrentEpoch u.state).toNat + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp ready)
      (by rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_le _ _)
  rw [exitEq]
  omega

/-! ## A booked source moves at most its price and what it gained since -/

/-- **From PQ, a source booked in a step ends with a bounded effective balance.**

Its effective balance at the end is at most its booked effective balance and its credits.

One band and its opening surplus add to that bound.

The credits are those of the whole run, from `x`; the booked balance is read at the step's end. -/
theorem booked_rise {g x a b u : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (pre : Run config checks x a) (step : Step config checks a b)
    (rest : Run config checks b u)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    {high : Nat}
    -- The epoch of `u` is at most `high + 1`.
    (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of the whole run are `events`.
    (replayed : ((pre.snoc step).append rest).balanceEvents high = .ok events)
    {i : Nat} {v : Validator}
    -- The validator at `i` in `b` is `v`.
    (atB : b.state.validators.data[i]? = some v) :
    -- The value at `u` fits that at `b`, the credits, one band and the opening surplus at `x`.
    effectiveAt u i ≤ v.effectiveBalance.toNat + credits i events + preset.upwardBand +
      openingSurplusAt x i := by
  obtain ⟨one, oneOk, -⟩ := history.balanceEvents_bounded (pre.snoc step) genesis high
  obtain ⟨two, twoOk, -⟩ :=
    (history.append (pre.snoc step)).balanceEvents_bounded rest genesis high
  have whole := Run.balanceEvents_append (pre.snoc step) rest high oneOk twoOk
  rw [replayed] at whole
  obtain rfl := Except.ok.inj whole
  have matched := (history.invariant genesis.invariant).balancesMatch
  have inside := (Array.getElem?_eq_some_iff.mp atB).1
  have rise := run_rise (pre.snoc step) rest pq matched bands cover oneOk twoOk inside
  have atBEff : effectiveAt b i = v.effectiveBalance.toNat := by
    simp [effectiveAt, atB]
  omega

/-! ## How many booked calls can land in the window -/

/-- A call is placed no earlier than its first epoch. -/
theorem call_first_le (call : DepartureQueueCall) : call.first.toNat ≤ call.epoch.toNat := by
  have placed := UInt64.le_iff_toNat_le.mp (placeInChurnQueue_spend call.computed).1
  rw [UInt64.toNat_max] at placed
  omega

/-- Calls that all start after `H` add no call placed by `H`. -/
theorem landing_le_take (cons : List (IndexedDepartureCall preset config)) (k H : Nat)
    (late : ∀ called ∈ cons.drop k, H + 1 ≤ called.call.first.toNat) :
    (cons.filter fun called => decide (called.call.epoch.toNat ≤ H)).length ≤ k := by
  have split := List.take_append_drop k cons
  have none : (cons.drop k).filter (fun called => decide (called.call.epoch.toNat ≤ H)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro called member placed
    have first := call_first_le called.call
    have after := late called member
    simp only [decide_eq_true_eq] at placed
    omega
  rw [← split, List.filter_append, none, List.append_nil]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

/-- **The calls of a run placed by epoch `H` are bounded by the requests of the payloads.**

They are at most the requests of one payload for each slot from the run's start through `H - 1`.

Calls booked from epoch `H - 1` on start after `H`.

That is because a call starts one epoch and the seed lookahead after its booking. -/
theorem landing_count_le {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (cons : List (IndexedDepartureCall preset config)) (H : Nat)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead is at least one epoch.
    (lookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Every call starts after the epoch of `x` and the lookahead.
    (fromX : ∀ called ∈ cons,
      (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        called.call.first.toNat)
    -- The calls are at most the request limit for each block of the tail.
    (total : cons.length ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * tail.blockCount)
    -- At a state `u`, all calls but the request limit per block so far start after its lookahead.
    (prefixes : ∀ {u : ForkedBeaconState preset} (first : Run config checks x u)
      (second : Run config checks u y), first.append second = tail →
      ∃ k, k ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * first.blockCount ∧
        ∀ called ∈ cons.drop k,
          (getCurrentEpoch u.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
            called.call.first.toNat) :
    -- The calls that land by `H` are at most one full epoch of requests for each epoch after `x`.
    (cons.filter fun called => decide (called.call.epoch.toNat ≤ H)).length ≤
      preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * preset.SLOTS_PER_EPOCH.toNat *
        (H - (getCurrentEpoch x.state).toNat) := by
  have xy := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  by_cases early : H ≤ (getCurrentEpoch x.state).toNat
  · -- Every call starts after `H`.
    have zero := landing_le_take cons 0 H fun called member => by
      have := fromX called (by simpa using member)
      omega
    omega
  by_cases short : (getCurrentEpoch y.state).toNat + 1 ≤ H
  · -- The whole run ends before `H`, so it has few blocks.
    have blocks := Run.blockCount_le_epochs tail positive
    have filtered := List.length_filter_le
      (fun called : IndexedDepartureCall preset config => decide (called.call.epoch.toNat ≤ H))
      cons
    have room : ((getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch x.state).toNat) ≤
        H - (getCurrentEpoch x.state).toNat := by omega
    calc (cons.filter fun called => decide (called.call.epoch.toNat ≤ H)).length
        ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * tail.blockCount :=
          filtered.trans total
      _ ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
          (((getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch x.state).toNat) *
            preset.SLOTS_PER_EPOCH.toNat) := Nat.mul_le_mul_left _ blocks
      _ ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
          ((H - (getCurrentEpoch x.state).toNat) * preset.SLOTS_PER_EPOCH.toNat) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room)
      _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm preset.SLOTS_PER_EPOCH.toNat]
  · -- Split the run at epoch `H - 1`; the calls after it start after `H`.
    obtain ⟨z, pre, post, at_, split⟩ := tail.exists_epoch_split (H - 1) (by omega) (by omega)
    obtain ⟨k, small, late⟩ := prefixes pre post split.symm
    have counted := landing_le_take cons k H fun called member => by
      have := late called member
      omega
    have blocks := Run.blockCount_le_epochs pre positive
    have room : ((getCurrentEpoch z.state).toNat + 1 - (getCurrentEpoch x.state).toNat) ≤
        H - (getCurrentEpoch x.state).toNat := by omega
    calc (cons.filter fun called => decide (called.call.epoch.toNat ≤ H)).length
        ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * pre.blockCount :=
          counted.trans small
      _ ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
          (((getCurrentEpoch z.state).toNat + 1 - (getCurrentEpoch x.state).toNat) *
            preset.SLOTS_PER_EPOCH.toNat) := Nat.mul_le_mul_left _ blocks
      _ ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
          ((H - (getCurrentEpoch x.state).toNat) * preset.SLOTS_PER_EPOCH.toNat) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room)
      _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm preset.SLOTS_PER_EPOCH.toNat]

/-! ## What the booked calls that land can move -/

/-- **The calls of a queue trace placed by epoch `H` move a bounded amount.**

They move at most the carry and one churn `cap` for each epoch from `lower` through `H`.

Those epochs also come after the queue's first open epoch. -/
theorem landed_le {earliest last : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls last left) (lower H cap : Nat)
    (starts : ∀ call ∈ calls, lower ≤ call.first.toNat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) :
    ((calls.filter fun call => decide (call.epoch.toNat ≤ H)).map (·.amount.toNat)).sum ≤
      available.toNat + (H + 1 - max lower (earliest.toNat + 1)) * cap := by
  have spent := trace_window_envelope_from trace (fun _ => cap) lower H starts
    fun call member _ _ _ _ => rates call member
  refine spent.trans ?_
  split
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    exact Nat.le_refl _
  · exact Nat.zero_le _

/-! ## The churn under the ceiling, and credits on a prefix of the replay -/

/-- From Gloas, take a consolidation churn read at a state whose total is at most `A`.

It is at most the churn at `A`. -/
theorem consolidationChurn_le {f : Fork} {state : BeaconState preset f} (gloas : .glamsterdam ≤ f)
    {A : Gwei} {churn : Gwei} (computed : getConsolidationChurnLimit config state = .ok churn)
    (bound : ∀ total, getTotalActiveBalance state = .ok total → total.toNat ≤ A.toNat) :
    churn.toNat ≤ consolidationChurnAt config preset A := by
  obtain ⟨total, totalOk, -, -⟩ := (getConsolidationChurnLimit_ok_iff_of_gloas gloas).mp computed
  rw [getConsolidationChurnLimit_eq_consolidationChurnAt gloas totalOk computed]
  exact consolidationChurnAt_mono config (bound total totalOk)

/-- **From PQ, under `BoundedBefore`, each tail step reads at most the churn at the ceiling.** -/
theorem boundedBefore_rates {x u : ForkedBeaconState preset} {tail : Run config checks x u}
    (pq : .pq ≤ x.fork) {A : Gwei} (bounded : BoundedBefore tail A) :
    ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b), tail.Contains step →
      ∀ rate : Gwei, getConsolidationChurnLimit config a.state = .ok rate →
        rate.toNat ≤ consolidationChurnAt config preset A := by
  intro a b step member rate computed
  obtain ⟨pre, post, same⟩ := tail.contains_split step member
  have ceiling := bounded pre step post same.symm
  have gloas : .glamsterdam ≤ a.fork :=
    Nat.le_trans (by decide) (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))
  exact consolidationChurn_le gloas computed fun total ok => ceiling.1 pre .nil rfl total ok

theorem creditsAtOf_append (source : BalanceSource) (j : Nat)
    (one two : List (BalanceEvent preset)) :
    creditsAtOf source j (one ++ two) = creditsAtOf source j one + creditsAtOf source j two := by
  simp [creditsAtOf, List.map_append, List.sum_append]

theorem creditsAtOf_le_of_prefix (source : BalanceSource) (j : Nat)
    {one two : List (BalanceEvent preset)} (prefix_ : one <+: two) :
    creditsAtOf source j one ≤ creditsAtOf source j two := by
  obtain ⟨rest, rfl⟩ := prefix_
  rw [creditsAtOf_append]
  exact Nat.le_add_right _ _

theorem consolidationCreditsAt_le_of_prefix (j : Nat) {one two : List (BalanceEvent preset)}
    (prefix_ : one <+: two) : consolidationCreditsAt j one ≤ consolidationCreditsAt j two := by
  obtain ⟨rest, rfl⟩ := prefix_
  rw [consolidationCreditsAt_append]
  exact Nat.le_add_right _ _

theorem creditsOf_le_of_prefix (source : BalanceSource) {one two : List (BalanceEvent preset)}
    (prefix_ : one <+: two) : creditsOf source one ≤ creditsOf source two := by
  obtain ⟨rest, rfl⟩ := prefix_
  simp [creditsOf, List.map_append, List.sum_append]

/-- The consolidation credits of a position, as `creditsAtOf` reads them. -/
theorem creditsAtOf_consolidations (j : Nat) (events : List (BalanceEvent preset)) :
    creditsAtOf .consolidations j events = consolidationCreditsAt j events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [creditsAtOf, consolidationCreditsAt, List.map_cons, List.sum_cons,
      List.filter_cons] at ih ⊢
    by_cases h : e.source = .consolidations
    · simp [h, ih]
    · simp [h, ih]

/-! ## The budget of the sources, one term of `fundedWithin` at a time -/

/-- A list of calls summed by index, over any indices, is at most its whole sum. -/
theorem sum_index_le (S : Finset Nat) (f : IndexedDepartureCall preset config → Nat) :
    ∀ calls : List (IndexedDepartureCall preset config),
      ∑ j ∈ S, ((calls.filter fun c => decide (c.index = some j)).map f).sum ≤ (calls.map f).sum
  | [] => by simp
  | c :: rest => by
    have ih := sum_index_le S f rest
    have expand : ∀ j, (((c :: rest).filter fun c' => decide (c'.index = some j)).map f).sum =
        (if c.index = some j then f c else 0) +
          ((rest.filter fun c' => decide (c'.index = some j)).map f).sum := by
      intro j
      by_cases h : c.index = some j <;> simp [h]
    have one : ∑ j ∈ S, (if c.index = some j then f c else 0) ≤ f c := by
      cases h : c.index with
      | none => simp
      | some a =>
        simp only [Option.some.injEq]
        rw [Finset.sum_ite_eq]
        split <;> omega
    simp only [expand, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    omega

/-- **The opening surpluses of any positions are at most the surplus that `x` shows.** -/
theorem surplus_sum_le {x : ForkedBeaconState preset} (px : .pq ≤ x.fork)
    (matched : BalancesMatch x.state) (S : Finset Nat) :
    ∑ j ∈ S, openingSurplusAt x j ≤ (stakeSeen config x px).surplus := by
  have value : (stakeSeen config x px).surplus = ∑ i ∈ Finset.range x.state.validators.data.size,
      surplus preset (pointAt x i) := rfl
  have izar : .izar ≤ x.fork := Nat.le_trans (by decide) px
  have opening : ∀ j, openingSurplusAt x j = surplus preset (pointAt x j) := fun j => by
    simp [openingSurplusAt, izar]
  rw [value]
  simp only [opening]
  apply Finset.sum_le_sum_of_ne_zero
  intro j _ positive
  refine Finset.mem_range.mpr (Nat.lt_of_not_le fun beyond => positive ?_)
  have outside : x.state.balances.data.size ≤ j := by rw [matched]; exact beyond
  simp [surplus, pointAt, actualBalanceAt, Array.getElem?_eq_none outside]

/-- The entries of the queue at `x` that `queuedBy W` counts. -/
def queuedEntries (x : ForkedBeaconState preset) (px : .pq ≤ x.fork) (W : Nat) :
    List PendingConsolidation :=
  (x.state.pendingConsolidations (Nat.le_trans (by decide) px)).data.toList.filter fun entry =>
    (x.state.validators.data[entry.sourceIndex.toNat]?).any fun v =>
      decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch x.state).toNat + W)

/-- **The reserves of the sources that `queuedBy W` counts are at most `queuedBy W`.**

The reserves may be summed over any positions.

This needs the queue to name each source once. -/
theorem queuedReserves_le {x : ForkedBeaconState preset} (px : .pq ≤ x.fork) (W : Nat)
    (nodup : ((x.state.pendingConsolidations (Nat.le_trans (by decide) px)).data.toList.map
      (·.sourceIndex.toNat)).Nodup) (S : Finset Nat) :
    ∑ j ∈ S, (if j ∈ (queuedEntries x px W).map (·.sourceIndex.toNat) then reserveAt x j
      else 0) ≤ (stakeSeen config x px).queuedBy W := by
  have value : (stakeSeen config x px).queuedBy W =
      ((queuedEntries x px W).map fun entry => reserveAt x entry.sourceIndex.toNat).sum := rfl
  have nodupQ : ((queuedEntries x px W).map (·.sourceIndex.toNat)).Nodup :=
    nodup.sublist (List.filter_sublist.map _)
  have whole := List.sum_toFinset (reserveAt x) nodupQ
  rw [List.map_map] at whole
  rw [value]
  calc ∑ j ∈ S, (if j ∈ (queuedEntries x px W).map (·.sourceIndex.toNat) then reserveAt x j
        else 0)
      ≤ ∑ j ∈ ((queuedEntries x px W).map (·.sourceIndex.toNat)).toFinset,
          (if j ∈ (queuedEntries x px W).map (·.sourceIndex.toNat) then reserveAt x j
            else 0) := by
        apply Finset.sum_le_sum_of_ne_zero
        intro j _ positive
        by_cases inside : j ∈ (queuedEntries x px W).map (·.sourceIndex.toNat)
        · exact List.mem_toFinset.mpr inside
        · simp [inside] at positive
    _ = ∑ j ∈ ((queuedEntries x px W).map (·.sourceIndex.toNat)).toFinset, reserveAt x j :=
        Finset.sum_congr rfl fun j member => by simp [List.mem_toFinset.mp member]
    _ = _ := whole

/-- The epochs that the landing calls can use are at most those that `landedWithin` reads. -/
theorem landed_epochs_le (high now delay L e : Nat) :
    high + 1 - delay + 1 - max (now + 1 + L) (e + 1) ≤
      high + 1 - now + 1 - (max e (now + 1 + L) + delay - now) := by
  simp only [Nat.max_def]
  split <;> split <;> omega

/-! ## A source that moves gains at most its budget -/

/-- The calls of a ledger that land by `H`. -/
def landingCalls (cons : List (IndexedDepartureCall preset config)) (H : Nat) :
    List (IndexedDepartureCall preset config) :=
  cons.filter fun called => decide (called.call.epoch.toNat ≤ H)

/-- What a source's credits over a replay can fund.

They are its rewards, slashing rewards, consolidation credits, and its deposits before a cutoff. -/
def sourceCredits (W j : Nat) (events : List (BalanceEvent preset)) : Nat :=
  creditsAtOf .rewards j events + creditsAtOf .slashings j events +
    creditsAtOf .consolidations j events + depositCreditsBefore W j events

/-- Take a slot whose deposits come before the cutoff.

A source's credits up to that slot are what its credits can fund. -/
theorem credits_le_sourceCredits {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (first : Run config checks x u) (px : .pq ≤ x.fork) {high : Nat}
    {before events : List (BalanceEvent preset)} (beforeOk : first.balanceEvents high = .ok before)
    (prefix_ : before <+: events) (j W : Nat) (late : (getCurrentEpoch u.state).toNat < W) :
    credits j before ≤ sourceCredits W j events := by
  obtain ⟨boundedB, sourcesB⟩ := events_pq genesis history first px beforeOk
  have four := credits_le_four j before boundedB sourcesB
  have epochs := Run.deposit_epochs genesis history first px beforeOk
  have deposits : creditsAtOf .deposits j before = depositCreditsBefore W j before :=
    (depositCreditsBefore_eq_of_all W j before fun e member source => by
      have := epochs e member source
      omega).symm
  have r := creditsAtOf_le_of_prefix .rewards j prefix_
  have sl := creditsAtOf_le_of_prefix .slashings j prefix_
  have c := creditsAtOf_le_of_prefix .consolidations j prefix_
  have d := depositCreditsBefore_le_of_prefix W j prefix_
  unfold sourceCredits
  omega

open _root_.EthLib.Consensus.Internal in
/-- **From PQ, a source that moves at a slot gains at most its budget.**

If the queue at `x` holds it, the budget is its reserve at `x`.

Else a call of the ledger booked it, and that call lands.

Then the budget is that call's price and one band, with its opening surplus.

Either way, its credits up to the slot add to the budget.

They count its deposits before its withdrawable epoch at the end of the run. -/
theorem source_gain_le {g x y u n : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {high : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    {cons : List (IndexedDepartureCall preset config)} {added : List PendingConsolidation}
    -- The calls are those of the added entries, in order.
    (index : cons.map (·.index) = added.map (fun c => some c.sourceIndex.toNat))
    -- Each assigned call epoch is the exit of its validator at `y`, and the delay fits after it.
    (exitC : ∀ called ∈ cons, ∀ i, called.index = some i →
      (called.call.epoch ≠ FAR_FUTURE_EPOCH →
        ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch = called.call.epoch) ∧
      called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (first : Run config checks x u)
    -- The slot step from `u` succeeds and gives `n`.
    (ok : advanceSlotAcross config checks u = .ok n)
    (second : Run config checks n y)
    -- The tail is the run to `u`, this slot step and the rest.
    (split : (first.snoc (.slot ok)).append second = tail)
    {k : Nat} {removedFirst : List PendingConsolidation}
    -- The queue of `u` is what is left of the queue of `x` and the first `k` added entries.
    (queueFirst : removedFirst ++ (u.state.pendingConsolidations (Nat.le_trans
        (Nat.le_trans (by decide) px) (fork_le_of_chainSteps first.chainSteps))).data.toList =
      (x.state.pendingConsolidations (Nat.le_trans (by decide) px)).data.toList ++ added.take k)
    -- Each of the first `k` calls books its validator at a step of the run to `u`.
    (booksFirst : ∀ p < k, ∀ called : IndexedDepartureCall preset config, cons[p]? = some called →
      ∀ i, called.index = some i →
      ∃ (a b : ForkedBeaconState preset) (pre : Run config checks x a)
        (step : Step config checks a b) (mid : Run config checks b u),
        (pre.snoc step).append mid = first ∧
          ((∃ v, b.state.validators.data[i]? = some v ∧
              v.effectiveBalance.toNat = called.call.amount.toNat) ∧
            ∀ v, a.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH))
    -- The state `u` is at PQ or later.
    (pqU : .pq ≤ u.fork)
    -- The slot from `u` ends an epoch.
    (cross : (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    {e : PendingConsolidation}
    -- `e` is in the consolidation queue of `u`.
    (member : e ∈ (u.state.pendingConsolidations (Nat.le_trans (by decide) pqU)).data.toList)
    -- The next epoch step from `u` moves a balance for `e`.
    (positive : 0 < consolidationGain u.state (getCurrentEpoch u.state + 1) e) :
    -- What `e` moves is at most the sum of these four parts.
    consolidationGain u.state (getCurrentEpoch u.state + 1) e ≤
      -- Its reserve at `x`, if `x` already had the source in its queue for the window.
      (if e.sourceIndex.toNat ∈ (queuedEntries x px (high + 1 -
          (getCurrentEpoch x.state).toNat)).map (·.sourceIndex.toNat) then
        reserveAt x e.sourceIndex.toNat else 0) +
      -- The booked price and one band of each of its calls that can land.
      (((landingCalls cons (high + 1 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)).filter
          fun c => decide (c.index = some e.sourceIndex.toNat)).map
        fun c => c.call.amount.toNat + preset.upwardBand).sum +
      -- Its opening surplus at `x`.
      openingSurplusAt x e.sourceIndex.toNat +
      -- Its own credits, with deposits only before it can withdraw.
      sourceCredits (withdrawableAt y e.sourceIndex.toNat) e.sourceIndex.toNat events := by
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  obtain ⟨w, read, unslashed, ready, gainEq⟩ := gain_pos positive
  rw [gainEq]
  -- The run splits at the slot, and the replay up to the slot is a prefix of the whole.
  have tailEq : tail = first.append ((Run.nil.snoc (.slot ok)).append second) := by
    rw [← split, Run.snoc_append_eq]
  obtain ⟨before, beforeOk, prefix_⟩ := Run.balanceEvents_prefix first
    ((Run.nil.snoc (.slot ok)).append second) high events (by rw [← tailEq]; exact replayed)
  have stepped := crossing_epoch ok cross
  have ny := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps second.chainSteps)
  have xu := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps first.chainSteps)
  have coverU : (getCurrentEpoch u.state).toNat ≤ high + 1 := by omega
  have reach := history.append first
  -- The source has an assigned exit, at least the delay before its withdrawable epoch.
  have electraU : .pectra ≤ u.fork := Nat.le_trans (by decide) pqU
  obtain ⟨w', read', -, delayed, assigned⟩ :=
    (reach.pendingConsolidation_invariant genesis electraU delayPos (fun _ => delays)).2 e member
  have sameW : w' = w := Option.some.inj (read'.symm.trans read)
  rw [sameW] at delayed assigned
  -- At the slot every queued source withdraws after the epoch.
  have queuedLate := ((reach.pendingConsolidationsOrdered genesis delayPos
    (fun _ => delays.delay)).2 electraU).2.1 e member w read
  have lateU : (getCurrentEpoch u.state).toNat < w.withdrawableEpoch.toNat := queuedLate.2.2
  have readyNat : w.withdrawableEpoch.toNat ≤ (getCurrentEpoch u.state).toNat + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp ready)
      (by rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_le _ _)
  -- The slot keeps its withdrawable epoch, and from there to the end it is frozen.
  obtain ⟨wn, readN, -, keptN⟩ := Step.slot_withdrawalKept ok pqU _ w read assigned
  have flag := slashedFlagAt_advanceSlotAcross ok e.sourceIndex.toNat
  simp only [slashedFlagAt, readN, read, Option.map_some, Option.getD_some] at flag
  obtain ⟨-, sameN⟩ := keptN (by rw [flag]; exact unslashed)
  have pqN : .pq ≤ n.fork := Nat.le_trans pqU (Step.slot ok).chainStep.fork_le
  have insideN := (Array.getElem?_eq_some_iff.mp readN).1
  have readyN : withdrawableAt n e.sourceIndex.toNat ≤ (getCurrentEpoch n.state).toNat := by
    simp only [withdrawableAt, readN, Option.map_some, Option.getD_some, sameN]
    omega
  have frozen := withdrawable_frozen genesis (reach.snoc (.slot ok)) second pqN caps delayPos
    twoSlots insideN readyN
  have cutoff : withdrawableAt y e.sourceIndex.toNat = w.withdrawableEpoch.toNat := by
    rw [frozen]
    simp [withdrawableAt, readN, sameN]
  have funded := credits_le_sourceCredits genesis history first px beforeOk prefix_
    e.sourceIndex.toNat (withdrawableAt y e.sourceIndex.toNat) (by rw [cutoff]; exact lateU)
  have effU : effectiveAt u e.sourceIndex.toNat = w.effectiveBalance.toNat := by
    simp [effectiveAt, read]
  -- The entry was queued at `x`, or a call of the ledger booked it.
  have mem : e ∈ (x.state.pendingConsolidations (Nat.le_trans (by decide) px)).data.toList ++
      added.take k := by
    rw [← queueFirst]
    exact List.mem_append_right _ member
  rcases List.mem_append.mp mem with inX | inAdded
  · -- Queued at `x`: the source counts at its reserve there.
    have inside :=
      history.pendingConsolidation_sources genesis delayPos (Nat.le_trans (by decide) px) e inX
    have s1 := effectiveAt_le_reserveAt_add_credits first px coverU beforeOk inside
    obtain ⟨vx, readX, -, -, assignedX⟩ :=
      (history.pendingConsolidation_invariant genesis (Nat.le_trans (by decide) px) delayPos
        (fun _ => delays)).2 e inX
    obtain ⟨wu, readU, -, keptU⟩ := first.withdrawableKept_pq px _ vx readX assignedX
    have sameU : wu = w := Option.some.inj (readU.symm.trans read)
    rw [sameU] at keptU
    obtain ⟨-, sameX⟩ := keptU unslashed
    have counted : e.sourceIndex.toNat ∈ (queuedEntries x px (high + 1 -
        (getCurrentEpoch x.state).toNat)).map (·.sourceIndex.toNat) := by
      refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨inX, ?_⟩, rfl⟩
      simp only [readX, Option.any_some, decide_eq_true_eq]
      rw [← sameX]
      omega
    simp only [counted, ↓reduceIte]
    omega
  · -- Booked in the run: the source moves at most its price, one band and its surplus.
    obtain ⟨p, at'⟩ := List.mem_iff_getElem?.mp inAdded
    have lt : p < (added.take k).length := (List.getElem?_eq_some_iff.mp at').1
    have small : p < k := Nat.lt_of_lt_of_le lt (List.length_take_le _ _)
    have at_ : added[p]? = some e := by rw [← List.getElem?_take_of_lt small]; exact at'
    obtain ⟨called, found, named⟩ : ∃ called, cons[p]? = some called ∧
        called.index = some e.sourceIndex.toNat := by
      have mapped := congrArg (·[p]?) index
      simp only [List.getElem?_map, at_, Option.map_some] at mapped
      cases foundC : cons[p]? with
      | none => simp [foundC] at mapped
      | some called =>
        simp only [foundC, Option.map_some, Option.some.injEq] at mapped
        exact ⟨called, rfl, mapped⟩
    obtain ⟨a, b, pre, step, mid, split', ⟨v, atB, amount⟩, -⟩ :=
      booksFirst p small called found _ named
    have rise := booked_rise genesis history pre step mid px bands coverU
      (by rw [split']; exact beforeOk) atB
    -- The call lands: the source's exit is the call's epoch, at least the delay before the slot.
    have calledIn := List.mem_of_getElem? found
    obtain ⟨exitY, fits⟩ := exitC called calledIn _ named
    have notFar : called.call.epoch ≠ FAR_FUTURE_EPOCH := by
      intro far
      rw [far] at fits
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
    obtain ⟨wy, readY, exitEq⟩ := exitY notFar
    obtain ⟨later, readL, keptL⟩ :=
      (((Run.nil (first := u)).snoc (.slot ok)).append second).registryLifecycle_of_pq
        (Nat.le_trans (by decide) pqU) |>.validators _ w read
    have sameL : later = wy := Option.some.inj (readL.symm.trans readY)
    rw [sameL] at keptL
    have exitSame := keptL.exitEpoch assigned
    have lands : called.call.epoch.toNat ≤
        high + 1 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
      rw [← exitEq, exitSame]
      omega
    have inLanding : called ∈ (landingCalls cons
        (high + 1 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)).filter
          fun c => decide (c.index = some e.sourceIndex.toNat) :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨calledIn, decide_eq_true lands⟩,
        decide_eq_true named⟩
    have priced := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun c : IndexedDepartureCall preset config => c.call.amount.toNat + preset.upwardBand)
      inLanding)
    omega

/-! ## The core: positions apart from the sources are funded -/

/-- What the calls of a list move, with one band each, is what they move and the bands. -/
theorem sum_price_band (L : List (IndexedDepartureCall preset config)) (band : Nat) :
    (L.map fun c => c.call.amount.toNat + band).sum =
      (L.map fun c => c.call.amount.toNat).sum + L.length * band := by
  induction L with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

open _root_.EthLib.Consensus.Internal in
/-- **From PQ, some positions of a tail are credited at most what the window funds.**

These are the positions that cannot withdraw before the end of the tail.

They are also apart from the tail's moving consolidation sources.

The bound adds the rewards and slashing rewards. -/
theorem funded_core {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {high A : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    (P : Finset Nat)
    -- No position of `P` can withdraw before the epoch of `y`.
    (unwithdrawn : ∀ j ∈ P, (getCurrentEpoch y.state).toNat ≤ withdrawableAt y j)
    -- No position of `P` is a consolidation source that gained in the tail.
    (apart : ∀ j ∈ P, ¬ SourceGains tail j) :
    -- The credits of `P` fit what the window funds, the rewards and the whistleblower rewards.
    ∑ j ∈ P, credits j events ≤
      fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events := by
  classical
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have xy := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have matched := (history.invariant genesis.invariant).balancesMatch
  -- The ledger of the window's consolidation calls, at the churn of the ceiling.
  obtain ⟨removed, added, cons, queue, index, trace, fromX, ratesC, exitC, total, books,
    prefixes⟩ := Run.consLedger px (consolidationChurnAt config preset (UInt64.ofNat A)) tail
      (boundedBefore_rates px bounded)
  set W := high + 1 - (getCurrentEpoch x.state).toNat with hW
  set H := high + 1 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat with hH
  set Src := (Finset.range y.state.validators.data.size).filter (SourceGains tail) with hSrc
  have disjoint : Disjoint P Src := Finset.disjoint_left.mpr fun j inP inS =>
    apart j inP (Finset.mem_filter.mp inS).2
  -- What each source can gain.
  let qpart := fun j => if j ∈ (queuedEntries x px W).map (·.sourceIndex.toNat) then
    reserveAt x j else 0
  let landpart := fun j => (((landingCalls cons H).filter
    fun c => decide (c.index = some j)).map fun c => c.call.amount.toNat + preset.upwardBand).sum
  let B := fun j => qpart j + landpart j + openingSurplusAt x j +
    sourceCredits (withdrawableAt y j) j events
  have gains := Run.gains_le_sources genesis history tail px delayPos delays B
    fun first ok second split pqU cross e member positive => by
      obtain ⟨k, -, removedFirst, queueFirst, -, -, booksFirst⟩ :=
        prefixes first ((Run.nil.snoc (.slot ok)).append second)
          (by rw [← Run.snoc_append_eq]; exact split)
      exact source_gain_le genesis history tail px caps bands delay delays twoSlots cover replayed
        index exitC first ok second split queueFirst booksFirst pqU cross member positive
  have consK := Run.consolidations_le_gains genesis history tail px delayPos delays replayed
    (P ∪ Src)
  rw [Finset.sum_union disjoint] at consK
  -- The credits of the positions, by source.
  obtain ⟨boundedE, sourcesE⟩ := events_pq genesis history tail px replayed
  have fourP : ∑ j ∈ P, credits j events ≤
      ∑ j ∈ P, creditsAtOf .rewards j events + ∑ j ∈ P, creditsAtOf .slashings j events +
        ∑ j ∈ P, creditsAtOf .deposits j events + ∑ j ∈ P, consolidationCreditsAt j events := by
    have each := Finset.sum_le_sum (s := P) fun j _ => credits_le_four j events boundedE sourcesE
    simp only [Finset.sum_add_distrib, creditsAtOf_consolidations] at each
    exact each
  -- The deposits of the positions and the sources, each up to its own cutoff.
  let Wk := fun j => if j ∈ P then high + 3 else withdrawableAt y j
  have depAll := Run.depositCreditsBefore_le genesis history tail px cover replayed delay (P ∪ Src)
    Wk fun {m' n'} pre ok rest split j memK early crossed v found => by
      have pqM : Fork.pq ≤ m'.fork := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
      -- A key that could withdraw by the slot's epoch keeps that withdrawable epoch to the end.
      by_contra notLate
      have pqN : Fork.pq ≤ n'.fork := Nat.le_trans pqM (Step.slot ok).chainStep.fork_le
      have insideN := (Array.getElem?_eq_some_iff.mp found).1
      have readyN : withdrawableAt n' j ≤ (getCurrentEpoch n'.state).toNat := by
        simp only [withdrawableAt, found, Option.map_some, Option.getD_some]
        omega
      have frozen := withdrawable_frozen genesis ((history.append pre).snoc (.slot ok)) rest
        pqN caps delayPos twoSlots insideN readyN
      have atN : withdrawableAt n' j = v.withdrawableEpoch.toNat := by
        simp only [withdrawableAt, found, Option.map_some, Option.getD_some]
      by_cases inP : j ∈ P
      · have late := unwithdrawn j inP
        have ny := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
        omega
      · simp only [Wk, inP, ↓reduceIte] at early
        omega
  rw [Finset.sum_union disjoint] at depAll
  have depP : ∑ j ∈ P, creditsAtOf .deposits j events =
      ∑ j ∈ P, depositCreditsBefore (Wk j) j events := by
    have epochs := Run.deposit_epochs genesis history tail px replayed
    refine Finset.sum_congr rfl fun j inP => ?_
    simp only [Wk, inP, ↓reduceIte]
    exact (depositCreditsBefore_eq_of_all _ j events fun e member source => by
      have := epochs e member source
      omega).symm
  have depS : ∑ j ∈ Src, depositCreditsBefore (Wk j) j events =
      ∑ j ∈ Src, depositCreditsBefore (withdrawableAt y j) j events :=
    Finset.sum_congr rfl fun j inS => by
      have outside : j ∉ P := Finset.disjoint_right.mp disjoint inS
      simp only [Wk, outside, ↓reduceIte]
  -- The rewards and slashing rewards of the positions and the sources.
  have rewK := sum_creditsAtOf_le .rewards (P ∪ Src) events
  have slashK := sum_creditsAtOf_le .slashings (P ∪ Src) events
  rw [Finset.sum_union disjoint] at rewK slashK
  -- What the sources gain, by term.
  have Bsplit : ∑ j ∈ Src, B j = ∑ j ∈ Src, qpart j + ∑ j ∈ Src, landpart j +
      ∑ j ∈ Src, openingSurplusAt x j + ∑ j ∈ Src, creditsAtOf .rewards j events +
      ∑ j ∈ Src, creditsAtOf .slashings j events +
      ∑ j ∈ Src, consolidationCreditsAt j events +
      ∑ j ∈ Src, depositCreditsBefore (withdrawableAt y j) j events := by
    simp only [B, sourceCredits, Finset.sum_add_distrib, creditsAtOf_consolidations]
    ring
  -- The queued reserves.
  have nodupX : ((x.state.pendingConsolidations (Nat.le_trans (by decide) px)).data.toList.map
      (·.sourceIndex.toNat)).Nodup := by
    have invX := (history.pendingConsolidation_invariant genesis (Nat.le_trans (by decide) px)
      delayPos (fun _ => delays)).1
    have mapped := List.Nodup.map (f := UInt64.toNat) (fun _ _ same => UInt64.toNat_inj.mp same)
      invX
    simpa [List.map_map, Function.comp_def] using mapped
  have qS : ∑ j ∈ Src, qpart j ≤ (stakeSeen config x px).queuedBy W :=
    queuedReserves_le (config := config) px W nodupX Src
  -- The landing calls: their prices and their bands.
  have landS : ∑ j ∈ Src, landpart j ≤
      ((landingCalls cons H).map fun c => c.call.amount.toNat).sum +
        (landingCalls cons H).length * preset.upwardBand := by
    have each := sum_index_le Src (fun c => c.call.amount.toNat + preset.upwardBand)
      (landingCalls cons H)
    rw [sum_price_band] at each
    exact each
  have lower : ∀ call ∈ cons.map (·.call),
      (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ call.first.toNat := by
    intro call member
    obtain ⟨called, inCons, rfl⟩ := List.mem_map.mp member
    exact fromX called inCons
  have rated : ∀ call ∈ cons.map (·.call),
      call.rate.toNat ≤ consolidationChurnAt config preset (UInt64.ofNat A) := by
    intro call member
    obtain ⟨called, inCons, rfl⟩ := List.mem_map.mp member
    exact ratesC called inCons
  have moved := landed_le trace _ H _ lower rated
  have sameMoved : (((cons.map (·.call)).filter fun call => decide (call.epoch.toNat ≤ H)).map
      (·.amount.toNat)).sum = ((landingCalls cons H).map fun c => c.call.amount.toNat).sum := by
    simp [landingCalls, List.filter_map, List.map_map, Function.comp_def]
  rw [sameMoved] at moved
  have epochsFit := landed_epochs_le high (getCurrentEpoch x.state).toNat
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat preset.MAX_SEED_LOOKAHEAD.toNat
    (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) px)).toNat
  rw [← hW, ← hH] at epochsFit
  have landedFit : ((landingCalls cons H).map fun c => c.call.amount.toNat).sum ≤
      landedWithin config preset (stakeSeen config x px) W A := by
    refine moved.trans ?_
    show _ ≤ (x.state.consolidationBalanceToConsume (Nat.le_trans (by decide) px)).toNat +
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat + (W + 1 -
        (max (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) px)).toNat
          ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat - (getCurrentEpoch x.state).toNat)) *
        consolidationChurnAt config preset (UInt64.ofNat A)
    have scaled := Nat.mul_le_mul_right (consolidationChurnAt config preset (UInt64.ofNat A))
      epochsFit
    omega
  have lookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
    have := window.seedRoom
    omega
  have counted : (landingCalls cons H).length ≤
      preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * preset.SLOTS_PER_EPOCH.toNat *
        (H - (getCurrentEpoch x.state).toNat) :=
    landing_count_le tail cons H (by omega) lookahead fromX total
    fun first second split => by
      obtain ⟨k, -, -, -, count, late, -⟩ := prefixes first second split
      exact ⟨k, count, late⟩
  have bandsFit :
      (landingCalls cons H).length * preset.upwardBand ≤ sourceRise config preset W := by
    unfold sourceRise
    have room : H - (getCurrentEpoch x.state).toNat =
        W - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
    rw [room] at counted
    exact Nat.mul_le_mul_right _ counted
  -- The surpluses.
  have surplusS := surplus_sum_le (config := config) px matched Src
  -- The deposit churn over the window.
  have depositWindow : ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
      depositChurnCap config .pq ≤ W * depositChurnCap config .pq :=
    Nat.mul_le_mul_right _ (by omega)
  have depositCarry : (stakeSeen config x px).depositCarry =
      (x.state.depositBalanceToConsume (Nat.le_trans (by decide) px)).toNat := rfl
  rw [Bsplit] at gains
  unfold fundedWithin
  rw [depositCarry]
  omega


/-! ## The ring of the end and of each update input -/

/-- From genesis, a validator that exits after an epoch can withdraw only after it. -/
theorem withdrawable_after_exit {g z : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g z) {j : Nat}
    {v : Validator} (found : z.state.validators.data[j]? = some v) {E : Nat}
    (alive : E < v.exitEpoch.toNat) : E < withdrawableAt z j := by
  have ordered := UInt64.le_iff_toNat_le.mp
    ((history.invariant genesis.invariant).exitsOrdered v (Array.mem_of_getElem? found))
  simp only [withdrawableAt, found, Option.map_some, Option.getD_some]
  omega

/-- **A key that exits after an epoch of a run's last state, or the one before, gained no slot.**

A source that gained at a slot exited by that slot's epoch, which is before the last state's. -/
theorem not_sourceGains {g x z : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (r : Run config checks x z)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) {j : Nat} {v : Validator}
    (found : z.state.validators.data[j]? = some v) {E : Nat}
    (late : (getCurrentEpoch z.state).toNat ≤ E + 1) (alive : E < v.exitEpoch.toNat) :
    ¬ SourceGains r j := by
  rintro ⟨u, n, first, ok, second, -, pqU, cross, e, inQueue, rfl, positive⟩
  have exited := gainer_exited genesis (history.append first) pqU delay delays
    ((Run.nil.snoc (.slot ok)).append second) inQueue positive found
  have crossed := crossing_epoch ok cross
  have nz := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps second.chainSteps)
  omega

open _root_.EthLib.Consensus.Internal in
/-- **S3. From PQ, the ring's members are credited at most what the window funds.**

The bound adds the rewards and the slashing rewards.

This holds for the ring of the tail's end.

It also holds for the ring of each update input inside the tail.

The credits of such a ring are read on the replay up to its step.

Each member is active at its ring's epoch, so it exits after that epoch.

A source that gained has exited by then, so the core bound applies to the ring. -/
theorem ringFunded : RingFunded config checks preset := by
  intro caps _ window bands delays delay twoSlots g x y genesis history tail px py high A events
    _ cover replayed bounded
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have start : AttestingSetsWellFormed g.state := .of_lt (by rw [genesis.phase0]; decide) _
  refine ⟨?_, ?_⟩
  · -- The ring of the end: its members are active at the end's epoch.
    have sets := (history.append tail).attestingSetsWellFormed window.seedRoom start
    have alive : ∀ j ∈ ringOf y py, ∃ v, y.state.validators.data[j]? = some v ∧
        (getCurrentEpoch y.state).toNat < v.exitEpoch.toNat := fun j member => by
      obtain ⟨v, found, active⟩ := ringOf_active py sets member
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
        UInt64.lt_iff_toNat_lt] at active
      exact ⟨v, found, active.2⟩
    refine funded_core genesis history tail px caps window bands delays delay twoSlots cover
      replayed bounded _ (fun j member => ?_) (fun j member => ?_)
    · obtain ⟨v, found, later⟩ := alive j member
      exact Nat.le_of_lt (withdrawable_after_exit genesis (history.append tail) found later)
    · obtain ⟨v, found, later⟩ := alive j member
      exact not_sourceGains genesis history tail delayPos delays found (Nat.le_succ _) later
  · -- An update input: its ring is the set its step's input reads, which the step's end keeps.
    rintro s ps before ⟨a, m, pre, step, rest, split, ⟨mid, upd⟩, replayedB⟩
    subst split
    obtain ⟨epochS, setsS, -, -, -⟩ := Models.Network.Run.UpdateAt.facts ps upd
    obtain ⟨slotRun, next, computed, contains, -⟩ := upd
    obtain ⟨front, back, -⟩ := Run.contains_split _ _ contains
    have pqA : Fork.pq ≤ a.fork := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
    have pqM : Fork.pq ≤ m.fork := Nat.le_trans pqA step.chainStep.fork_le
    have am : (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch mid).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps front.chainSteps)
    have up := step.chainStep.epoch_le_succ
    have my := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
    -- The step's end still reads the set of the input's epoch.
    have kept : getAttestingSet m.state pqM (getCurrentEpoch mid) =
        getAttestingSet mid ps (getCurrentEpoch mid) :=
      Models.Network.Run.getAttestingSet_kept window.lookahead window.three
        ((Run.nil.snoc (Step.slot computed)).append back) ps pqM
        (hi := (getCurrentEpoch mid).toNat + 1)
        (fun E low high => by
          have low' : (getCurrentEpoch mid).toNat ≤ E := low
          omega) (by omega)
    have sets := ((history.append pre).snoc step).attestingSetsWellFormed window.seedRoom start
    have alive : ∀ j ∈ ringOf s ps, ∃ v, m.state.validators.data[j]? = some v ∧
        (getCurrentEpoch mid).toNat < v.exitEpoch.toNat := fun j member => by
      obtain ⟨set, read, index, listed, rfl⟩ := mem_ringOf member
      rw [setsS, epochS, ← kept] at read
      obtain ⟨v, found, active⟩ := set_active pqM sets read listed
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
        UInt64.lt_iff_toNat_lt] at active
      exact ⟨v, found, active.2⟩
    -- The replay up to the step is a prefix of the tail's replay.
    obtain ⟨prior, priorOk, initial⟩ := (pre.snoc step).balanceEvents_prefix rest high events
      replayed
    obtain rfl : prior = before := by
      exact Except.ok.inj (priorOk.symm.trans replayedB)
    have boundedP : BoundedBefore (pre.snoc step) (UInt64.ofNat A) :=
      fun pre' step' rest' split' =>
        bounded pre' step' (rest'.append rest) (by rw [Run.append_assoc, split'])
    have core := funded_core genesis history (pre.snoc step) px caps window bands delays delay
      twoSlots (by omega) priorOk boundedP (ringOf s ps)
      (fun j member => by
        obtain ⟨v, found, later⟩ := alive j member
        have after := withdrawable_after_exit genesis ((history.append pre).snoc step) found later
        omega)
      (fun j member => by
        obtain ⟨v, found, later⟩ := alive j member
        exact not_sourceGains genesis history (pre.snoc step) delayPos delays found (by omega)
          later)
    have rewards := creditsOf_le_of_prefix .rewards initial
    have slashings := creditsOf_le_of_prefix .slashings initial
    omega


/-! ## The keys that cannot withdraw yet -/

open _root_.EthLib.Consensus.Internal in
/-- **From PQ, a source that gained at a slot of a tail can withdraw by the tail's end.**

The pass moves it only when it can withdraw by the next epoch.

The slot keeps its slashed flag, so its withdrawable epoch stays, and then it is frozen. -/
theorem gainer_withdrawable {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {j : Nat}
    (gains : SourceGains tail j) :
    withdrawableAt y j ≤ (getCurrentEpoch y.state).toNat := by
  obtain ⟨u, n, first, ok, second, -, pqU, cross, e, inQueue, rfl, positive⟩ := gains
  obtain ⟨w, read, unslashed, ready, -⟩ := gain_pos positive
  obtain ⟨w', read', -, -, assigned⟩ := ((history.append first).pendingConsolidation_invariant
    genesis (Nat.le_trans (by decide) pqU) delay (fun _ => delays)).2 e inQueue
  rw [Option.some.inj (read'.symm.trans read)] at assigned
  obtain ⟨z, atN, -, kept⟩ := Step.slot_withdrawalKept ok pqU _ w read assigned
  -- The slot keeps the slashed flag, so the withdrawable epoch stays.
  have flag := slashedFlagAt_advanceSlotAcross ok e.sourceIndex.toNat
  simp only [slashedFlagAt, read, atN, Option.map_some, Option.getD_some] at flag
  rw [unslashed] at flag
  obtain ⟨-, same⟩ := kept flag
  have crossed := crossing_epoch ok cross
  have readyNat : w.withdrawableEpoch.toNat ≤ (getCurrentEpoch u.state).toNat + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp ready)
      (by rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_le _ _)
  have pqN : Fork.pq ≤ n.fork := Nat.le_trans pqU (Step.slot ok).chainStep.fork_le
  have insideN := (Array.getElem?_eq_some_iff.mp atN).1
  have readyN : withdrawableAt n e.sourceIndex.toNat ≤ (getCurrentEpoch n.state).toNat := by
    simp only [withdrawableAt, atN, Option.map_some, Option.getD_some, same]
    omega
  have frozen := withdrawable_frozen genesis ((history.append first).snoc (.slot ok)) second
    pqN caps delay twoSlots insideN readyN
  have ny := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps second.chainSteps)
  omega

/-- **From PQ, some keys of a tail are credited at most what the window funds.**

These are the keys that can withdraw only after the end of the tail.

The bound adds the rewards and slashing rewards.

No source that gained is among them, since each such source can withdraw by the end. -/
theorem funded_unwithdrawn {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {high A : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    (P : Finset Nat)
    -- No position of `P` can withdraw yet at the end of the tail.
    (late : ∀ j ∈ P, (getCurrentEpoch y.state).toNat < withdrawableAt y j) :
    -- The credits of `P` fit what the window funds, the rewards and the whistleblower rewards.
    ∑ j ∈ P, credits j events ≤
      fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events :=
  funded_core genesis history tail px caps window bands delays delay twoSlots cover replayed
    bounded P (fun j member => Nat.le_of_lt (late j member)) fun j member gains => by
      have early := gainer_withdrawable genesis history tail caps (by omega) delays twoSlots gains
      have := late j member
      omega


/-- **K2. From PQ, the keys that cannot withdraw yet were credited at most what the window funds.**

The bound adds the rewards and the slashing rewards.

Each such key can withdraw only after the end's epoch, so `funded_unwithdrawn` applies to them. -/
theorem creditsFunded : CreditsFunded config checks preset := by
  intro caps _ window bands delays delay twoSlots g x y genesis history tail px _ high A events
    _ cover replayed bounded
  refine funded_unwithdrawn genesis history tail px caps window bands delays delay twoSlots cover
    replayed bounded _ fun j member => ?_
  simp only [unwithdrawn, Finset.mem_filter, Finset.mem_range] at member
  obtain ⟨inside, later⟩ := member
  obtain ⟨v, found⟩ : ∃ v, y.state.validators.data[j]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  simp only [found, Option.any_some, decide_eq_true_eq] at later
  simp only [withdrawableAt, found, Option.map_some, Option.getD_some]
  exact UInt64.lt_iff_toNat_lt.mp later

end EthLib.Consensus.DirectSafety
