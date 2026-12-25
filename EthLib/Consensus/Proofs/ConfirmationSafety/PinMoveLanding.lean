module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveWindow
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowRun
public import EthLib.Consensus.Proofs.AccountableSafetyPq.RefillTargets

/-!
# The consolidations that land in the window

`landing_credits` bounds what they credit to any validators that are not a source themselves.

`landing_target` finds the queued entry behind each credit, so it also bounds their count.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The stages of an epoch before the deposits keep what a landing reads of its source. -/
private theorem prefix_kept {c reset : BeaconState preset fork} (electra : .pectra ≤ fork)
    (epoch : EpochPrefix config checks c reset) : ExitedKept c reset := by
  have same : ∀ {k : EpochStage} {x y : BeaconState preset fork},
      EpochStage.Edge config checks k x y → (k = .justification ∨ k = .inactivity ∨
        k = .eth1Reset) → ExitedKept x y := fun edge which => by
    refine .of_validators ?_
    rcases which with rfl | rfl | rfl
    all_goals exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).1
  have rewards : ExitedKept epoch.scored epoch.rewarded :=
    .of_validators (by rw [processRewardsAndPenalties_frame epoch.rewardedOk])
  have slashings : ExitedKept epoch.registered epoch.slashed :=
    .of_validators (by rw [processSlashings_frame epoch.slashedOk])
  have registry : ExitedKept epoch.rewarded epoch.registered := by
    have computed := epoch.registeredOk
    have edge : EpochStage.Edge config checks .registry epoch.rewarded epoch.registered := computed
    have kept := (processRegistryUpdates_kept computed).1
    have registry := edge.registryKept
    intro i v found exited
    obtain ⟨w, wFound, key, effective, credentials, flag⟩ := kept i v found
    obtain ⟨w', wFound', life⟩ := registry.life.validators i v found
    obtain rfl := Option.some.inj (wFound.symm.trans wFound')
    obtain ⟨later, same⟩ := registry.withdrawable i v w found wFound exited
    have stored := stored_registryUpdates electra computed i
    rw [found, wFound] at stored
    refine ⟨w, wFound, effective, credentials, flag, life.exitEpoch exited, later,
      fun clear => ?_, Option.some.inj stored⟩
    rcases same with flagged | same
    · rw [flag] at flagged; rw [clear] at flagged; cases flagged
    · exact same
  exact (same epoch.justifiedOk (.inl rfl)).trans <|
    (same epoch.scoredOk (.inr (.inl rfl))).trans <| rewards.trans <| registry.trans <|
      slashings.trans (same epoch.resetOk (.inr (.inr rfl)))

/-- **From PQ, a slot's landings credit a validator at most the inflow that its start reads.** -/
theorem slot_landings_le {g m n : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g m) (ok : advanceSlotAcross config checks m = .ok n)
    (pq : .pq ≤ m.fork) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) {events : List (BalanceEvent preset)}
    (replayed : (Step.slot ok).balanceEvents = .ok events) (i : ℕ) :
    consolidationCreditsAt i events ≤ (Step.slot (checks := checks) ok).pinInflow i := by
  have electra : .pectra ≤ m.fork := Nat.le_trans (by decide) pq
  rcases slot_events_pq_before ok pq replayed with rfl | ⟨cached, middle, cachedOk, replayOk,
    beforeOk⟩
  · simp [consolidationCreditsAt]
  -- An epoch runs only in the last slot of an epoch.
  have crossing : (m.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 := by
    by_contra inside
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
    have nextEq : m.state.slot + 1 = run.next := by
      apply UInt64.toNat_inj.mp
      have bound := run.next.toNat_lt
      have := run.next_toNat
      rw [UInt64.toNat_add, UInt64.toNat_one]
      omega
    rcases slot_events_pq ok pq replayed with none | ⟨-, -, -, -, -, next⟩
    · subst none
      obtain ⟨_, _, epoch, _, _, split⟩ := funding_epoch_site beforeOk replayOk
      simp at split
    · rcases processEpochIfLastSlot_cases run.epochedOk with ⟨last, -⟩ | ⟨-, -⟩
      · exact inside (nextEq ▸ last)
      · have yEq : n = ⟨m.fork, advanced⟩ := processUpgrades_eq_of_pq pq upgraded
        subst yEq
        have dvd : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ m.state.slot.toNat + 1 := fun divides => by
          apply inside
          apply UInt64.toNat_inj.mp
          rw [nextEq, UInt64.toNat_mod, UInt64.toNat_zero, run.next_toNat]
          exact Nat.mod_eq_zero_of_dvd divides
        simp only [epochAt, getCurrentEpoch_toNat, advanceSlot_slot advancedOk] at next
        simp only [Nat.succ_div, dvd, ↓reduceIte] at next
        omega
  obtain ⟨reset, deposited, epoch, depositsEdge, landsEdge, split⟩ :=
    funding_epoch_site beforeOk replayOk
  have recorded := replayRewards_sources (by simp) epoch.replay
  have only : consolidationCreditsAt i events =
      actualBalanceAt ⟨m.fork, middle⟩ i - actualBalanceAt ⟨m.fork, deposited⟩ i := by
    unfold consolidationCreditsAt
    rw [split, List.filter_append, List.filter_append,
      List.filter_eq_nil_iff.mpr fun e member same => by
        rcases recorded e member with s | s | s <;> simp_all]
    simp [electra, creditAt]
  simp only [EpochStage.Edge, electra, ↓reduceDIte] at depositsEdge landsEdge
  -- From Izar the pending deposits only add validators.
  rw [processPendingDepositsAtFork_of_pq _ _ _ _ pq] at depositsEdge
  have deposits := processPendingDepositsIzar_frame depositsEdge
  obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass landsEdge
  have gain := (passConsolidations_gain passed).2 i
  have after : actualBalanceAt ⟨m.fork, middle⟩ i = actualBalanceAt ⟨m.fork, result.1⟩ i := by
    simp only [actualBalanceAt, balances]
  -- The pass reads the queue and the sources as the slot's start shows them.
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  have slotEq : deposited.slot = m.state.slot := by
    have one := epoch.trace.transport (fun a b : BeaconState preset m.fork => b.slot = a.slot)
      (fun _ => rfl) (fun one two => Eq.trans two one)
      fun _ _ _ _ done => (EpochStage.action_cases.mp done).slot_eq
    rw [show deposited.slot = reset.slot by rw [deposits.rest], one,
      (frame_processSlot cachedOk).slot]
  have queue : deposited.pendingConsolidations electra = m.state.pendingConsolidations electra := by
    have one := epoch.trace.transport (fun a b : BeaconState preset m.fork =>
        b.pendingConsolidations = a.pendingConsolidations)
      (fun _ => rfl) (fun one two => Eq.trans two one)
      fun stage member _ _ done => (EpochStage.action_cases.mp done).samePendingQueue (by
        revert member; cases stage <;> decide)
    rw [show deposited.pendingConsolidations = reset.pendingConsolidations by rw [deposits.rest],
      one, cachedEq]
  have kept : ExitedKept m.state deposited :=
    (ExitedKept.of_validators (by rw [cachedEq])).trans <|
      (prefix_kept electra epoch.toEpochPrefix).trans fun i v found _ =>
        ⟨v, (deposits.getElem? (Array.getElem?_eq_some_iff.mp found).1).trans found, rfl, rfl,
          rfl, rfl,
          UInt64.le_refl _, fun _ => rfl, rfl⟩
  have assigned := (history.pendingConsolidation_invariant genesis electra delay
    (fun _ => delays)).2
  have epochEq : getCurrentEpoch deposited = getCurrentEpoch m.state := by
    simp only [getCurrentEpoch, slotEq]
  rw [only, after]
  simp only [Step.pinInflow, pq, ↓reduceDIte, crossing, ↓reduceIte]
  rw [queue, epochEq] at gain
  refine (Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact gain)).trans ?_
  refine List.sum_le_sum fun e member => ?_
  split
  swap
  · exact Nat.le_refl _
  obtain ⟨v, found, -, -, exited⟩ := assigned e member
  obtain ⟨w, read, effective, -, flag, -, -, held, -⟩ := kept _ v found exited
  unfold consolidationGain
  simp only [found, read]
  cases clear : v.slashed
  · simp [held clear, effective, flag, clear]
  · simp [flag, clear]

/-- What the landings of a step credit validator `i`. A block lands nothing. -/
def stepLanded (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot ok => consolidationCreditsAt i (stepEvents (Step.slot (checks := checks) ok))
  | .block .. => 0

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- A step's landings credit a validator at most the inflow that the step reads. -/
theorem stepLanded_le (setup : Setup history state) {m z : ForkedBeaconState preset}
    (pre : Run config checks ⟨.pq, fin⟩ m) (step : Step config checks m z) (i : ℕ) :
    stepLanded i step ≤ step.pinInflow i := by
  cases step with
  | block => exact Nat.zero_le _
  | slot ok =>
    have delay := setup.delay
    obtain ⟨events, eventsOk⟩ :=
      (Step.slot ok : Step config checks m z).balanceEvents_ok_any_fork
    have same : stepEvents (Step.slot (checks := checks) ok) = events := by
      simp [stepEvents, eventsOk]
    simp only [stepLanded, same]
    exact slot_landings_le setup.genesis (history.append pre) ok (Setup.pq pre) (by omega)
      setup.delays eventsOk i

/-- The landings of a run credit a validator that is no source at most its share.

`last` can be any state in the run's last epoch or later, up to the epoch after the call's. -/
theorem landed_le_share (setup : Setup history state) {y last : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, fin⟩ ⟨.pq, y⟩)
    (before : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch last).toNat)
    (short : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (deep : pinDepth state fin ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : ℕ} (outside : ¬ pinInflowCharged last fin i) :
    runSum (stepLanded i) run ≤ pinInflowShare last fin i := by
  have each : ∀ i, runSum (stepLanded i) run ≤ run.pinInflow i := fun i => by
    have all : ∀ {z : ForkedBeaconState preset} (run : Run config checks ⟨.pq, fin⟩ z),
        runSum (stepLanded i) run ≤ run.pinInflow i := fun run => by
      induction run with
      | nil => exact Nat.le_refl _
      | snoc pre step ih => exact Nat.add_le_add ih (stepLanded_le setup pre step i)
    exact all run
  have call := setup.call
  exact (each i).trans <| Run.pinInflow_le_share setup.genesis history run (Nat.le_refl _) last
    setup.delays setup.apart setup.window.seedRoom
    (by unfold pinDepth at deep ⊢; dsimp only at call ⊢; omega) before outside

/-- The shares of any validators are within `pinLandingMass`. -/
theorem shares_le {y : BeaconState preset .pq}
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1) (P : Finset ℕ) :
    ∑ i ∈ P, pinInflowShare y fin i ≤ pinLandingMass state fin := by
  refine (pinInflowShare_sum_le y fin P).trans ?_
  unfold pinConsolidationInflow pinLandingMass pinLandings
  simp only [show Fork.pectra ≤ Fork.pq by decide, ↓reduceDIte, Nat.one_mul]
  refine (List.Sublist.map _ ?_).sum_le_sum fun _ _ => Nat.zero_le _
  unfold pinInflowEntries
  refine List.monotone_filter_right _ fun e due => ?_
  unfold pinInflowDue pinInflowCutoff at due
  revert due
  cases fin.validators.data[e.sourceIndex.toNat]? with
  | none => simp
  | some v =>
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
    exact fun ⟨clear, due⟩ => ⟨clear, by omega⟩

/-- **The landings of a run credit validators that are no source at most `pinLandingMass`.** -/
theorem landing_credits (setup : Setup history state) {y : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, fin⟩ ⟨.pq, y⟩)
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (deep : pinDepth state fin ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (P : Finset ℕ) (outside : ∀ i ∈ P, ¬ pinInflowCharged y fin i) :
    ∑ i ∈ P, runSum (stepLanded i) run ≤ pinLandingMass state fin :=
  (Finset.sum_le_sum fun i member =>
    landed_le_share setup run (Nat.le_refl _) short deep (outside i member)).trans
      (shares_le short P)

/-- **A validator with a landing is the target of an entry in `pinLandings`.** -/
theorem landing_target (setup : Setup history state) {m z : ForkedBeaconState preset}
    (pre : Run config checks ⟨.pq, fin⟩ m) (step : Step config checks m z)
    (early : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch state).toNat)
    (deep : pinDepth state fin ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {i : ℕ}
    (landed : stepLanded i step ≠ 0) :
    ∃ e ∈ pinLandings state fin, e.targetIndex.toNat = i := by
  have inflow := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero landed) (stepLanded_le setup pre step i)
  cases step with
  | block => exact absurd rfl landed
  | slot ok =>
    have pqM := Setup.pq pre
    have electra : .pectra ≤ m.fork := Nat.le_trans (by decide) pqM
    simp only [Step.pinInflow, pqM, ↓reduceDIte] at inflow
    split at inflow
    swap
    · exact absurd inflow (Nat.lt_irrefl 0)
    obtain ⟨x, member, positive⟩ := List.exists_mem_ne_zero_of_sum_ne_zero (Nat.ne_of_gt inflow)
    obtain ⟨e, inQueue, rfl⟩ := List.mem_map.mp member
    split at positive
    swap
    · exact absurd rfl positive
    rename_i target
    refine ⟨e, ?_, target⟩
    unfold consolidationGain at positive
    cases read : m.state.validators.data[e.sourceIndex.toNat]? with
    | none => simp [read] at positive
    | some v =>
      simp only [read] at positive
      split at positive
      swap
      · exact absurd rfl positive
      rename_i payable
      obtain ⟨clear, due⟩ := payable
      have dueNat := UInt64.le_iff_toNat_le.mp due
      have top := getCurrentEpoch_succ_lt_farFuture setup.twoSlots m.state
      have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at dueNat
      have delay := setup.delay
      have call := setup.call
      have inFin := Run.consolidationsDue_subset_of_pq setup.genesis history pre (Nat.le_refl _)
        (by omega) setup.delays ((getCurrentEpoch m.state).toNat + 1)
        (by unfold pinDepth at deep; dsimp only; omega) e inQueue v read dueNat
      obtain ⟨vF, readF, -, -, exited⟩ := (history.pendingConsolidation_invariant setup.genesis
        (show Fork.pectra ≤ Fork.pq by decide) (by omega) (fun _ => setup.delays)).2 e inFin
      have kept := Run.registryKept (history.invariant setup.genesis.invariant) pre
        (.inr (show Fork.izar ≤ Fork.pq by decide))
      have earlier := UInt64.le_iff_toNat_le.mp (kept.withdrawable _ vF v readF read exited).1
      have clearF : vF.slashed = false := by
        cases flag : vF.slashed
        · rfl
        · obtain ⟨u, uRead, uFlag⟩ := kept.slashed _ vF readF flag
          rw [read, Option.some.injEq] at uRead
          subst uRead
          rw [clear] at uFlag
          cases uFlag
      unfold pinLandings
      simp only [show Fork.pectra ≤ Fork.pq by decide, ↓reduceDIte]
      refine List.mem_filter.mpr ⟨inFin, ?_⟩
      simp only [readF, Option.any_some, clearF, Bool.not_false, Bool.true_and, decide_eq_true_eq]
      omega

/-- A validator that can't withdraw before the end of a run is not the source of a landing. -/
theorem not_charged (setup : Setup history state) {y : BeaconState preset .pq} {i : ℕ}
    (present : Present config ⟨.pq, fin⟩ i (getCurrentEpoch y).toNat) :
    ¬ pinInflowCharged y fin i := by
  intro charged
  unfold pinInflowCharged pinInflowQueue at charged
  simp only [show Fork.pectra ≤ Fork.pq by decide, ↓reduceDIte, List.any_eq_true,
    beq_iff_eq] at charged
  obtain ⟨e, member, rfl⟩ := charged
  obtain ⟨inQueue, due⟩ := List.mem_filter.mp member
  have delay := setup.delay
  obtain ⟨v, read, -, ordered, -⟩ := (history.pendingConsolidation_invariant setup.genesis
    (show Fork.pectra ≤ Fork.pq by decide) (by omega) (fun _ => setup.delays)).2 e inQueue
  unfold pinInflowDue pinInflowCutoff at due
  simp only [read, Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le] at due
  obtain ⟨⟨t, -, active, late⟩, -⟩ := present
  obtain ⟨w, found, live⟩ := isActiveAt_eq_true_iff.mp active
  obtain rfl : v = w := Option.some.inj (read.symm.trans found)
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
  have := UInt64.lt_iff_toNat_lt.mp live.2
  omega

end EthLib.Consensus.PinMove
