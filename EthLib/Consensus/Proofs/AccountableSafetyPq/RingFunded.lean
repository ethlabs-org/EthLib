module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveLanding
public import EthLib.Consensus.Proofs.Transition.BranchLedger
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations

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

/-- **From PQ, each event of a tail's replay stays within its credit limit and has one of four
sources when it has credit.** -/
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

/-- What deposit events credit position `j`, counting an event only if its epoch is before
`W - 1`.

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
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) {high : Nat}
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (S : Finset Nat)
    (W : Nat → Nat)
    (held : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (ok : advanceSlotAcross config checks m = .ok n) (rest : Run config checks n y),
      (pre.snoc (.slot ok)).append rest = tail → ∀ j ∈ S,
        (getCurrentEpoch m.state).toNat + 1 < W j →
        (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat →
        ∀ v, n.state.validators.data[j]? = some v →
          (getCurrentEpoch m.state).toNat < v.withdrawableEpoch.toNat) :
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

/-- A member of a state's ring is a validator active at the state's epoch. -/
theorem ringOf_active {s : ForkedBeaconState preset} (ps : .pq ≤ s.fork)
    (sets : AttestingSetsWellFormed s.state) {i : Nat} (member : i ∈ ringOf s ps) :
    ∃ v, s.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch s.state) = true := by
  unfold ringOf at member
  split at member
  · rename_i set read
    obtain ⟨index, listed, rfl⟩ := Finset.mem_image.mp member
    have inList := List.mem_toFinset.mp listed
    have inside := sets.inRange ps _ set read index inList
    exact ⟨_, Array.getElem?_eq_getElem inside,
      sets.active ps _ set read index inList _ (Array.getElem?_eq_getElem inside)⟩
  · simp at member

open _root_.EthLib.Consensus.Internal in
/-- **A key live at a later state could not withdraw at any earlier slot that crosses an epoch.**

Live means unexited, or exiting no earlier than the later state's epoch. -/
theorem unwithdrawn_of_live {g m n u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g m)
    (ok : advanceSlotAcross config checks m = .ok n) (rest : Run config checks n u)
    (pq : .pq ≤ m.fork) (caps : CapOrder preset) {j : Nat}
    (live : ∃ v, u.state.validators.data[j]? = some v ∧
      (v.exitEpoch = FAR_FUTURE_EPOCH ∨ (getCurrentEpoch u.state).toNat ≤ v.exitEpoch.toNat))
    (crossed : (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat)
    (w : Validator) (atN : n.state.validators.data[j]? = some w) :
    (getCurrentEpoch m.state).toNat < w.withdrawableEpoch.toNat := by
  by_contra withdrawn
  have nu := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have forkEpoch := UInt64.le_iff_toNat_le.mp
    (history.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  have top : (getCurrentEpoch u.state).toNat ≤ FAR_FUTURE_EPOCH.toNat :=
    Nat.le_of_lt_succ (getCurrentEpoch u.state).toNat_lt
  have exitLe := UInt64.le_iff_toNat_le.mp
    (((history.snoc (.slot ok)).invariant genesis.invariant).exitsOrdered w
      (Array.mem_of_getElem? atN))
  have assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
    rw [far] at exitLe
    omega
  obtain ⟨v, atU, exitU⟩ := live
  -- The rest of the run starts at PQ, so it does not cross into Izar.
  have uncrossed := CapStep.run rest caps fun early _ =>
    absurd (Nat.le_trans (by decide) (Nat.le_trans pq (Step.slot ok).chainStep.fork_le))
      (Nat.not_le_of_lt early)
  rcases (uncrossed.1.frozen j w v atN atU assigned).1 with same | ⟨-, lowered⟩
  · rcases exitU with far | late
    · exact assigned (same ▸ far)
    · rw [same] at late
      omega
  · rcases exitU with far | late
    · rw [lowered] at far
      rw [far] at forkEpoch
      omega
    · rw [lowered] at late
      omega

/-! ## Consolidations, one slot at a time -/

/-- What the queue of pending consolidations at a slot's start can move, if the slot runs an
epoch: the effective balance of each unslashed source that can withdraw by the next epoch. -/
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
  | .block _ _ _ _ => 0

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
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (K : Finset Nat) :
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

The epoch only rises, and a validator unslashed at the end was unslashed at the start, with the
same withdrawable epoch. -/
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

end EthLib.Consensus.DirectSafety
