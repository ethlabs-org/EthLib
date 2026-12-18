module

public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPostBookings
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowForest
import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift

/-!
# Proofs: a queued consolidation books its source's effective balance in the churn

This is the booking case of the deep inflow's booking invariant (pq-orbit-swarm task 350).

It reads the consolidation churn of `queueConsolidation` (`Requests.lean`:140).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

-- The churn queue places the source's effective balance at its exit epoch.
--
-- The state after the request keeps that epoch and the churn left as its churn pair.
/-- Queueing a consolidation books the source's effective balance in the consolidation churn.

The new churn pair is the queue's result, and it is the source's exit epoch. -/
theorem queueConsolidation_booking {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ∃ first churn epoch left : UInt64,
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first ∧
      getConsolidationChurnLimit config state = .ok churn ∧
      churnQueue (state.earliestConsolidationEpoch electra) first churn
        (state.consolidationBalanceToConsume electra) source.effectiveBalance = .ok (epoch, left) ∧
      after.earliestConsolidationEpoch electra = epoch ∧
      after.consolidationBalanceToConsume electra = left := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
  refine ⟨run.churn.firstEpoch, run.churn.perEpochChurn, run.churn.epoch, run.churn.left,
    run.churn.firstEpochOk, run.churn.perEpochChurnOk, run.churn.placed, ?_, ?_⟩ <;>
  · simp only [written, BeaconState.putValidator]

variable {checks : SignatureChecks}

-- Only a slot step changes the fork, and its last upgrade reaches PQ from a due Izar state.
--
-- When the slot also crosses into Izar, the Heze registrations stay eligible up to that upgrade.
/-- From genesis, the step into PQ ends at the PQ fork epoch.

If the step also crosses into Izar, every assigned exit after it is at most the Izar fork epoch.

A registered validator has no exit, and the Izar upgrade lowers every other assigned exit.

The PQ upgrade then copies the validators. -/
theorem Step.pqCrossing_exits_le {g x p : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (step : Step config checks x p) (early : x.fork < .pq) (late : .pq ≤ p.fork) :
    getCurrentEpoch p.state = config.PQ_FORK_EPOCH ∧
      (x.fork < .izar → ∀ (i : Nat) (w : Validator), p.state.validators.data[i]? = some w →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≤ config.IZAR_FORK_EPOCH) := by
  cases step with
  | block engine signed due ok => exact absurd (Nat.lt_of_lt_of_le early late) (Nat.lt_irrefl _)
  | slot ok =>
    obtain ⟨advanced, slotOk, upgraded⟩ := bind_ok_iff.mp ok
    have eligibleX := run.registeredEligible genesis
    refine (fun all => ⟨all.2.2.1 late, fun before =>
      (all.2.2.2 before (Nat.le_trans (by decide) late)).2⟩) (processUpgrades_induction_due
      (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩) (property := fun z => z.state.slot = advanced.slot ∧
        (∀ (heze : .hegota ≤ z.fork) (before : z.fork < .izar),
          RegisteredValidatorsEligible z.state ⟨heze, before⟩) ∧
        (.pq ≤ z.fork → getCurrentEpoch z.state = config.PQ_FORK_EPOCH) ∧
        (x.fork < .izar → .izar ≤ z.fork →
          getCurrentEpoch z.state = config.IZAR_FORK_EPOCH ∧
            ∀ (i : Nat) (w : Validator), z.state.validators.data[i]? = some w →
              w.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≤ config.IZAR_FORK_EPOCH))
      (fun {pre post} due held nextOk => ?_)
      ⟨rfl, fun heze before => advanceSlot_registeredEligible slotOk (eligibleX heze before),
        fun pq => absurd (Nat.lt_of_lt_of_le early pq) (Nat.lt_irrefl _),
        fun before izar => absurd (Nat.lt_of_lt_of_le before izar) (Nat.lt_irrefl _)⟩ upgraded)
    obtain ⟨slot, eligible, -, crossed⟩ := held
    have slotPost : post.val.state.slot = advanced.slot :=
      (upgradeFrame_upgradeNext nextOk).slot.trans slot
    have same : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
      simp only [getCurrentEpoch, slotPost, slot]
    refine ⟨slotPost, fun heze before => upgradeNext_registeredEligible nextOk eligible heze before,
      fun pq => same.trans (upgradeNext_pq_validators_eq due nextOk pq).1,
      fun before izar => ?_⟩
    by_cases preEarly : pre.fork < .izar
    · -- The upgrade into Izar lowers each assigned exit to its epoch.
      obtain ⟨epoch, exits⟩ := upgradeNext_izar_exit_le due nextOk preEarly izar eligible
      refine ⟨same.trans epoch, fun i w found assigned => ?_⟩
      rw [← epoch]
      exact exits i w found assigned
    · -- From Izar the next upgrade is into PQ, which keeps the validators.
      have preIzar : .izar ≤ pre.fork := Nat.le_of_not_lt preEarly
      obtain ⟨epoch, exits⟩ := crossed before preIzar
      have pq : .pq ≤ post.val.fork := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt preIzar post.property)
      have kept := (upgradeNext_pq_validators_eq due nextOk pq).2
      refine ⟨same.trans epoch, fun i w found assigned => ?_⟩
      rw [kept] at found
      exact exits i w found assigned

end EthLib.Consensus

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The bookings of keys whose exits land in a window after `c` and by `H` fit its churns.

Each key has no exit at `split` and one at `last`, in `(c, H]`, with `c` past `split`'s opening.

It is `Run.pinPostBookings_le` with the window's bounds free; one overshoot per queue adds.

They also fit, once, what `split`'s queues carry above the PQ churns, `pinCarryExcess split`. -/
theorem Run.pinWindowBookings_le {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (caps : CapOrder preset) (order : ExitChurnOrder config)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ 2 * 10 ^ 17)
    (pq : .pq ≤ fork)
    {split last : BeaconState preset fork}
    (toSplit : Run config checks g ⟨fork, split⟩)
    (toLast : Run config checks ⟨fork, split⟩ ⟨fork, last⟩) (post : Finset ValidatorIndex)
    (c H : ℕ) (opened : (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c)
    (fresh : ∀ v ∈ post, ∃ old w, split.validators.data[v.toNat]? = some old ∧
      old.exitEpoch = FAR_FUTURE_EPOCH ∧ last.validators.data[v.toNat]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ c < w.exitEpoch.toNat ∧ w.exitEpoch.toNat ≤ H) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks toLast post booked ∧
      stake booked post ≤ 2 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
        (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
        pinCarryExcess (config := config) split := by
  classical
  set M := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  -- An exit outside the queues is at the Izar fork epoch, at or before the PQ one and the split's.
  have pqLe : config.PQ_FORK_EPOCH.toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (toSplit.pqForkEpoch_le genesis pq)
  have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ config.PQ_FORK_EPOCH.toNat :=
    UInt64.le_iff_toNat_le.mp (toSplit.izarForkEpoch_le_pq genesis pq)
  -- Each step of the run reads a total of at most `pinCoreTotal`.
  have stepTotals {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : toLast.Contains step) :
      ∀ total, getTotalActiveBalance a.state = .ok total →
        total.toNat ≤ (pinCoreTotal config preset).toNat := by
    obtain ⟨pre, -, -⟩ := toLast.contains_split step member
    exact fun _ ok => pinCoreTotal_bounds genesis caps fits
      (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)) (toSplit.append pre) ok
  obtain ⟨exitsBefore, exitsAfter, consolidations, matched, exitCases, consolidationTrace,
      exitRates, consolidationRates⟩ :=
    DirectSafety.Run.departureCallTraces_seatsLowered toLast electra
      (consolidationCapAt config preset (pinCoreTotal config preset))
      (exitCapAt config preset (pinCoreTotal config preset))
      (fun step member => by
        obtain ⟨pre, -, -⟩ := toLast.contains_split step member
        exact (Run.invariant genesis.invariant (toSplit.append pre)).registryIndexable)
      (fun _ member _ computed => exitChurnLimit_le_exitCapAt order (stepTotals member) computed)
      (fun _ member _ _ computed =>
        consolidationChurnLimit_le_capAt order (stepTotals member) computed)
  -- The run stays at PQ, so one exit trace runs from the split.
  obtain ⟨-, empty, exitTrace⟩ := exitCases.resolve_right fun ⟨early, _⟩ =>
    absurd (Nat.lt_of_lt_of_le early (Nat.le_trans (by decide) pq)) (Nat.lt_irrefl _)
  subst empty
  rw [List.append_nil] at exitRates matched
  -- Each key has a call of its own, which its charge matches.
  have pick : ∀ v ∈ post, ∃ x ∈ exitsBefore ++ consolidations,
      x.index = some v.toNat ∧ c < x.call.epoch.toNat ∧ x.call.epoch.toNat ≤ H ∧
      x.call.amount.toNat ≤ M ∧
      ∃ charge ∈ toLast.departureCharges, charge.index = v.toNat ∧
        charge.amount = x.call.amount.toNat := by
    intro v member
    obtain ⟨old, w, found, unset, after, finite, landed, due⟩ := fresh v member
    obtain ⟨charge, charged, index, epoch⟩ :=
      departure_charge_of_assigned_lowered toLast v.toNat old w found after unset finite
    have epochEq : charge.epoch = w.exitEpoch.toNat := epoch.resolve_right fun ⟨_, atFork⟩ => by
      rw [atFork] at landed
      omega
    have amount : charge.amount ≤ M := by
      have bound := charge_amount_le genesis caps (toSplit.append toLast) charge
        (by rw [Run.departureCharges_append]; exact List.mem_append_right _ charged)
      simpa [capMaxAt_of_pq pq] using bound
    rcases matched charge charged with ⟨x, xIn, xIndex, xEpoch, xAmount⟩ | ⟨-, atFork⟩
    · refine ⟨x, xIn, by rw [xIndex, index], by omega, by omega, by omega,
        charge, charged, index, xAmount.symm⟩
    · omega
  by_cases emptyPost : post = ∅
  · exact ⟨fun _ => 0, by simp [emptyPost, PinPostBooked], by simp [emptyPost, stake]⟩
  obtain ⟨v0, inPost0⟩ := Finset.nonempty_iff_ne_empty.mpr emptyPost
  obtain ⟨x0, -⟩ := pick v0 inPost0
  have : Nonempty (IndexedDepartureCall preset config) := ⟨x0⟩
  choose! call callIn callIndex callAfter callWithin callAmount callCharge using pick
  refine ⟨fun v => (call v).call.amount.toNat, fun v member => ?_, ?_⟩
  · obtain ⟨charge, charged, index, amount⟩ := callCharge v member
    exact ⟨charge, charged, index, amount⟩
  have injective : ∀ a ∈ post, ∀ b ∈ post, call a = call b → a = b := by
    intro a inA b inB same
    have indices :=
      (callIndex a inA).symm.trans ((congrArg (·.index) same).trans (callIndex b inB))
    exact UInt64.toNat_inj.mp (Option.some.inj indices)
  -- The calls of one queue fit its churn over the window and one overshoot.
  have queueSum (xs : List (IndexedDepartureCall preset config)) {e0 e1 : Epoch} {a0 l1 : Gwei}
      (trace : DepartureQueueTrace e0 a0 (xs.map (·.call)) e1 l1) (cap : ℕ)
      (rates : ∀ x ∈ xs, x.call.rate.toNat ≤ cap) (X : ℕ)
      (carry : c < e0.toNat → a0.toNat ≤ cap + X)
      (S : Finset ValidatorIndex) (sub : S ⊆ post) (inXs : ∀ v ∈ S, call v ∈ xs) :
      ∑ v ∈ S, (call v).call.amount.toNat ≤ M + (H - c) * cap + X := by
    rw [← Finset.sum_image (f := fun x : IndexedDepartureCall preset config =>
      x.call.amount.toNat) (fun a inA b inB same => injective a (sub inA) b (sub inB) same)]
    have bound := trace_window_selected_carry_le (·.call) xs trace
      (fun x => decide (x ∈ S.image call)) c H cap M X rates
      (fun x _ chosen => by
        obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
        exact callAmount v (sub inS))
      carry
    refine Nat.le_trans (sum_le_list_sum _ (xs.filter fun x => decide (x ∈ S.image call) &&
      decide (c < x.call.epoch.toNat) && decide (x.call.epoch.toNat ≤ H))
        (fun x => x.call.amount.toNat) fun x member => ?_) bound
    obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
    refine List.mem_filter.mpr ⟨inXs v inS, ?_⟩
    simp only [member, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨callAfter v (sub inS), callWithin v (sub inS)⟩
  -- The split's carries, where they count, fit one churn and their part of its own excess.
  obtain ⟨exitCarry, consolidationCarry⟩ :=
    Run.pinCarries_within genesis caps order fits pq toSplit .nil
  let inExit := fun v => call v ∈ exitsBefore
  have two : ∑ v ∈ post, (call v).call.amount.toNat =
      ∑ v ∈ post.filter inExit, (call v).call.amount.toNat +
        ∑ v ∈ post.filter (fun v => ¬ inExit v), (call v).call.amount.toNat :=
    (Finset.sum_filter_add_sum_filter_not post inExit _).symm
  have exitPart := queueSum exitsBefore exitTrace _ exitRates _
    (fun late => exitCarry (by dsimp only at late ⊢; omega)) (post.filter inExit)
    (Finset.filter_subset _ _) (fun v member => (Finset.mem_filter.mp member).2)
  have consolidationPart := queueSum consolidations consolidationTrace _ consolidationRates _
    (fun late => consolidationCarry (by dsimp only at late ⊢; omega))
    (post.filter fun v => ¬ inExit v) (Finset.filter_subset _ _)
    (fun v member => by
      obtain ⟨inPost, notExit⟩ := Finset.mem_filter.mp member
      rcases List.mem_append.mp (callIn v inPost) with inExits | inConsolidations
      · exact absurd inExits notExit
      · exact inConsolidations)
  unfold stake
  simp only [exitCapAt, consolidationCapAt] at exitPart consolidationPart
  simp only [pinCarryExcess, queueCarryExcess] at exitPart consolidationPart ⊢
  simp only [pinExitChurn, pinConsolidationChurn] at exitPart consolidationPart ⊢
  rw [Nat.mul_add]
  omega

-- The run passes its first PQ state, at the PQ fork epoch.
--
-- A charged source with no exit there was booked on the run after it.
/-- **The charged consolidations at `fin` fit the churns of the call's window, plus their rise.**

Split the run from genesis at its first PQ state, `split`.

The charged sources with no exit in `split`'s registry, `post`, were booked from `split` to `fin`.

Their bookings fit the window's churns and `pinCarryExcess split`.

Each source adds its rise from its booking to `fin`.

The other charged sources count at their measure at `fin`.

They were created after the upgrade, or their exits were booked during Izar, before `split`.

`drained` says that no charged source has the Izar fork epoch as its exit.

So each booked exit is the exit at `fin`, the withdrawal delay before its withdrawable epoch.

`late` puts the window after the bookings that the first PQ state can read. -/
theorem Run.pinConsolidationInflow_le_bookings {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (order : ExitChurnOrder config)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ 2 * 10 ^ 17)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {fin call : BeaconState preset .pq} (history : Run config checks g ⟨.pq, fin⟩)
    (late : config.PQ_FORK_EPOCH.toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ (getCurrentEpoch fin).toNat)
    (drained : ∀ i, pinInflowCharged call fin i → ∀ v, fin.validators.data[i]? = some v →
      v.exitEpoch ≠ config.IZAR_FORK_EPOCH) :
    ∃ (split : BeaconState preset .pq) (_ : Run config checks g ⟨.pq, split⟩)
      (toFin : Run config checks ⟨.pq, split⟩ ⟨.pq, fin⟩) (booked : ValidatorIndex → ℕ),
      let sources := ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset
      let post := sources.filter fun v =>
        (split.validators.data[v.toNat]?).map (·.exitEpoch) = some FAR_FUTURE_EPOCH
      PinPostBooked config checks toFin post booked ∧
      stake booked post ≤ 2 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
        ((getCurrentEpoch call).toNat - (getCurrentEpoch fin).toNat) *
          (pinExitChurn config preset + pinConsolidationChurn config preset) +
        pinCarryExcess (config := config) split ∧
      pinConsolidationInflow 1 call fin ≤ stake booked post +
        ∑ v ∈ post, (pinInflowMass fin v.toNat - booked v) +
        ∑ v ∈ sources \ post, pinInflowMass fin v.toNat := by
  classical
  have before : g.fork < .pq := by rw [genesis.phase0]; decide
  obtain ⟨x, p, toX, step, tail, -, early, reached⟩ :=
    Run.split_at_flip history (fun z => .pq ≤ z.fork) (Nat.not_le_of_lt before) (Nat.le_refl _)
  obtain ⟨pEpoch, -⟩ :=
    Step.pqCrossing_exits_le genesis toX step (Nat.lt_of_not_le early) reached
  obtain ⟨pFork, split⟩ := p
  obtain rfl : pFork = .pq := PinBranchDrift.eq_pq_of_le reached
  have toSplit := toX.snoc step
  have electraF : Fork.pectra ≤ Fork.pq := by decide
  have orderedF :=
    history.pendingConsolidationsOrdered genesis withdrawDelay (fun _ => delays.delay)
  -- A charged source is unslashed at `fin`, exits, and withdraws in the window.
  have charged : ∀ i, pinInflowCharged call fin i → ∃ v,
      fin.validators.data[i]? = some v ∧ v.slashed = false ∧
      v.withdrawableEpoch.toNat ≤ (getCurrentEpoch call).toNat ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch fin).toNat < v.withdrawableEpoch.toNat := by
    intro i chargedI
    unfold pinInflowCharged pinInflowQueue at chargedI
    simp only [electraF, ↓reduceDIte, List.any_eq_true, beq_iff_eq] at chargedI
    obtain ⟨e, member, rfl⟩ := chargedI
    unfold pinInflowEntries at member
    obtain ⟨inQueue, due⟩ := List.mem_filter.mp member
    obtain ⟨v, read, -, -, assigned⟩ := (orderedF.1 electraF).2 e inQueue
    have bound := ((orderedF.2 electraF).2.1 e inQueue v read).2.2
    unfold pinInflowDue pinInflowCutoff at due
    simp only [read, Option.any_some, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at due
    exact ⟨v, read, due.1, UInt64.le_iff_toNat_le.mp due.2, assigned, bound⟩
  -- Each source in the queue's sources is charged.
  have ofSource : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      pinInflowCharged call fin v.toNat := by
    intro v member
    obtain ⟨e, inQueue, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    exact List.any_eq_true.mpr ⟨e, inQueue, by simp⟩
  set sources := ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset with sourcesDef
  set post := sources.filter fun v =>
    (split.validators.data[v.toNat]?).map (·.exitEpoch) = some FAR_FUTURE_EPOCH with postDef
  set c := (getCurrentEpoch fin).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  set H := (getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  have forkEpoch : (getCurrentEpoch split).toNat = config.PQ_FORK_EPOCH.toNat :=
    congrArg UInt64.toNat pEpoch
  have opened : (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c := by
    omega
  -- A source in `post` had no exit at `split`, and its exit at `fin` is in the window.
  have fresh : ∀ v ∈ post, ∃ old w, split.validators.data[v.toNat]? = some old ∧
      old.exitEpoch = FAR_FUTURE_EPOCH ∧ fin.validators.data[v.toNat]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ c < w.exitEpoch.toNat ∧ w.exitEpoch.toNat ≤ H := by
    intro v member
    obtain ⟨inSources, unset⟩ := Finset.mem_filter.mp member
    obtain ⟨old, atSplit, far⟩ := Option.map_eq_some_iff.mp unset
    have chargedV := ofSource v inSources
    obtain ⟨w, read, unslashed, due, assigned, after⟩ := charged _ chargedV
    have offFork := drained _ chargedV w read
    have exact := history.withdrawable_eq_exit_delay_of_ne_fork genesis delays _ w read
      unslashed assigned offFork
    have window : c < w.exitEpoch.toNat ∧ w.exitEpoch.toNat ≤ H := by omega
    exact ⟨old, w, atSplit, far, read, assigned, window⟩
  obtain ⟨booked, bookedOn, bound⟩ := Run.pinWindowBookings_le genesis caps order fits
    (Nat.le_refl _) toSplit tail post c H opened fresh
  refine ⟨split, toSplit, tail, booked, bookedOn, ?_, ?_⟩
  · refine Nat.le_trans bound (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _) _)
    omega
  -- The charge sums the measure of each source once, since the sources are distinct.
  have nodup : ((pinInflowQueue call fin).map (·.sourceIndex)).Nodup := by
    unfold pinInflowQueue pinInflowEntries
    simp only [electraF, ↓reduceDIte]
    exact ((orderedF.1 electraF).1).sublist (List.filter_sublist.map _)
  have total : pinConsolidationInflow 1 call fin =
      ∑ v ∈ sources, pinInflowMass fin v.toNat := by
    rw [sourcesDef, List.sum_toFinset _ nodup, List.map_map]
    unfold pinConsolidationInflow pinInflowQueue
    simp only [electraF, ↓reduceDIte, Nat.one_mul]
    rfl
  rw [total, ← Finset.sum_filter_add_sum_filter_not sources
    (fun v => (split.validators.data[v.toNat]?).map (·.exitEpoch) = some FAR_FUTURE_EPOCH)]
  have rest : sources.filter (fun v =>
      ¬ (split.validators.data[v.toNat]?).map (·.exitEpoch) = some FAR_FUTURE_EPOCH) =
      sources \ post := by
    ext v
    simp only [postDef, Finset.mem_filter, Finset.mem_sdiff, not_and]
    exact ⟨fun ⟨inS, out⟩ => ⟨inS, fun _ => out⟩, fun ⟨inS, out⟩ => ⟨inS, out inS⟩⟩
  rw [rest, ← postDef]
  have rise : ∑ v ∈ post, pinInflowMass fin v.toNat ≤
      stake booked post + ∑ v ∈ post, (pinInflowMass fin v.toNat - booked v) := by
    unfold stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by omega
  omega

end EthLib.Consensus.Models.Network
