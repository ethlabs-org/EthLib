module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatRecords
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
import all EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatBlock
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatEpoch

/-!
# The PQ trace of the departure queues

From PQ the consolidation queue also books the seats of the attesting set.

A run's departures and handovers are each matched to a call of the queues.

Both queues are traced from the start of the run to its end.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A step that starts before PQ charges no handover. -/
private theorem handoverCharges_of_lt {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (early : x.fork < .pq) : step.handoverCharges = [] := by
  unfold Step.handoverCharges
  exact dite_eq_right_of_eq_false (eq_false (Nat.not_le_of_lt early))

/-- Before PQ, a step's calls give its PQ form, with every departure matched. -/
private theorem seatStep_of_lt {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) (targetEarly : y.fork < .pq) (cap exitCap : Nat)
    (indexable : x.state.RegistryIndexable)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config x.state = .ok rate → rate.toNat ≤ cap) :
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  obtain ⟨exits, consolidations, -, covered, exitTrace, consolidationTrace, exitBelow,
    consolidationBelow, -⟩ :=
    step_indexedTrace_sites_cap step electra indexable targetElectra targetEarly cap exitCap
      exitRates (fun site member _ rate computed => by
        obtain ⟨u, w, found, contained, -, same⟩ :=
          consolidationSite_rate_beforePq (Run.nil.snoc step) targetEarly site
            (by simpa [Run.consolidationSites] using member)
        cases contained with
        | last => exact rates rate (same rate computed)
        | earlier member => cases member)
  refine ⟨exits, consolidations, fun charge member =>
    .inl (covered.step_charges step charge member), ?_, exitTrace, consolidationTrace,
    exitBelow, consolidationBelow⟩
  rw [handoverCharges_of_lt step (Nat.lt_of_le_of_lt step.chainStep.fork_le targetEarly)]
  intro _ member
  cases member

/-- The PQ trace of a run, from the PQ form of each of its steps. -/
private theorem run_seats_of_steps {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (cap exitCap : Nat)
    (steps : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ (uElectra : .pectra ≤ u.fork) (wElectra : .pectra ≤ w.fork),
        SeatStep (config := config) exitCap cap step uElectra wElectra) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      (∀ charge ∈ tail.departureCharges,
        (∃ called ∈ exits ++ consolidations, called.index = some charge.index ∧
          called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
        charge.epoch ≤ (getCurrentEpoch y.state).toNat) ∧
      (∀ handover ∈ tail.handoverCharges, ∃ called ∈ consolidations,
        called.index = some handover.index ∧ called.call.epoch.toNat = handover.epoch ∧
          handover.amount ≤ called.call.amount.toNat ∧
          ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
            ∃ j : ValidatorIndex, called.call.amount.toNat ≤
              max (effectiveAtIndex u.state j).toNat
                (max preset.MIN_ACTIVATION_BALANCE.toNat
                  preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)) ∧
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.exitBalanceToConsume
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))) ∧
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.consolidationBalanceToConsume
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))) ∧
      (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) := by
  induction tail with
  | nil =>
    exact ⟨[], [], by simp [Run.departureCharges], by simp [Run.handoverCharges],
      .nil _ _, .nil _ _, by simp, by simp⟩
  | @snoc middle last pre step ih =>
    have middleElectra := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨firstExits, firstConsolidations, firstMatched, firstHandovers, firstExitTrace,
      firstConsolidationTrace, firstExitRates, firstConsolidationRates⟩ :=
      ih (fun step' contained => steps step' (.earlier contained step))
    obtain ⟨lastExits, lastConsolidations, lastMatched, lastHandovers, lastExitTrace,
      lastConsolidationTrace, lastExitRates, lastConsolidationRates⟩ :=
      steps step (.last pre step) middleElectra
        (Nat.le_trans middleElectra step.chainStep.fork_le)
    have later := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    refine ⟨firstExits ++ lastExits, firstConsolidations ++ lastConsolidations,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro charge member
      rcases List.mem_append.mp member with earlier | latest
      · rcases firstMatched charge earlier with ⟨called, present, paired⟩ | low
        · refine .inl ⟨called, ?_, paired⟩
          simp only [List.mem_append] at present ⊢
          exact present.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h))
        · exact .inr (low.trans later)
      · rcases lastMatched charge latest with ⟨called, present, paired⟩ | low
        · refine .inl ⟨called, ?_, paired⟩
          simp only [List.mem_append] at present ⊢
          exact present.elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))
        · exact .inr low
    · intro handover member
      rcases List.mem_append.mp member with earlier | latest
      · obtain ⟨called, present, index, epoch, amount, u, w, found, contained, entrant⟩ :=
          firstHandovers handover earlier
        exact ⟨called, List.mem_append_left _ present, index, epoch, amount, u, w, found,
          .earlier contained step, entrant⟩
      · obtain ⟨called, present, index, epoch, amount, entrant⟩ := lastHandovers handover latest
        exact ⟨called, List.mem_append_right _ present, index, epoch, amount, _, _, step,
          .last pre step, entrant⟩
    · simpa only [List.map_append] using firstExitTrace.append lastExitTrace
    · simpa only [List.map_append] using firstConsolidationTrace.append lastConsolidationTrace
    · intro called member
      exact (List.mem_append.mp member).elim (firstExitRates called) (lastExitRates called)
    · intro called member
      exact (List.mem_append.mp member).elim
        (firstConsolidationRates called) (lastConsolidationRates called)

/-- The upgrade to PQ carries both departure queues. -/
private theorem upgradeToPq_queues {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl⟩
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-- Each validator keeps its exit, or gets one at most a bound. -/
private structure ExitsLowered {f h : Fork} (bound : Nat) (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch.toNat ≤ bound)

private theorem ExitsLowered.of_data {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (bound : Nat) (same : t.validators.data = s.validators.data) :
    ExitsLowered bound s t :=
  ⟨Nat.le_of_eq (by rw [same]), fun _ v found => ⟨v, by rw [same]; exact found, .inl rfl⟩⟩

private theorem ExitsLowered.trans {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h} {bound : Nat}
    (one : ExitsLowered bound s t) (two : ExitsLowered bound t u) : ExitsLowered bound s u :=
  ⟨Nat.le_trans one.size_le two.size_le, fun i v found => by
    obtain ⟨m, middle, first⟩ := one.validators i v found
    obtain ⟨w, last, second⟩ := two.validators i m middle
    refine ⟨w, last, ?_⟩
    rcases second with same | low
    · rcases first with same' | low'
      · exact .inl (same.trans same')
      · exact .inr (by rw [same]; exact low')
    · exact .inr low⟩

/-- The upgrade to PQ keeps each exit, or lowers it to its current epoch. -/
private theorem upgradeToPq_exitsLowered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ExitsLowered (getCurrentEpoch pre).toNat pre post := by
  obtain ⟨size, roles⟩ := computeValidators_spec (upgradeToPq_validators ok)
  refine ⟨Nat.le_of_eq size.symm, fun i v found => ?_⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have outside : i < post.validators.data.size := size ▸ inside
  refine ⟨post.validators.data[i], Array.getElem?_eq_getElem outside, ?_⟩
  have read : pre.validators.data[i] = v := (Array.getElem?_eq_some_iff.mp found).2
  have written := upgradePqValidator_eq (roles i inside outside)
  rw [read] at written
  rw [written]
  split
  · split <;> exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr (UInt64.le_iff_toNat_le.mp Std.min_le_right)

/-- From Electra, a slot's upgrades carry both queues, and keep or lower each exit to its epoch.

Only the upgrade to PQ lowers an exit. -/
private theorem upgrades_crossing {s t : ForkedBeaconState preset}
    (electra : .pectra ≤ s.fork) (ok : processUpgrades config checks s = .ok t) :
    ∃ targetElectra : .pectra ≤ t.fork,
      t.state.earliestExitEpoch targetElectra = s.state.earliestExitEpoch electra ∧
      t.state.exitBalanceToConsume targetElectra = s.state.exitBalanceToConsume electra ∧
      t.state.earliestConsolidationEpoch targetElectra =
        s.state.earliestConsolidationEpoch electra ∧
      t.state.consolidationBalanceToConsume targetElectra =
        s.state.consolidationBalanceToConsume electra ∧
      ExitsLowered (getCurrentEpoch s.state).toNat s.state t.state := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have nextElectra := Nat.le_trans electra (Nat.le_of_lt next.property)
    have epoch : getCurrentEpoch next.val.state = getCurrentEpoch s.state := by
      simp only [getCurrentEpoch, (upgradeFrame_upgradeNext nextOk).slot]
    obtain ⟨targetElectra, e₁, b₁, e₂, b₂, lowered⟩ := ih next nextElectra rest
    rw [epoch] at lowered
    obtain ⟨fork, state⟩ := s
    change Fork.pectra ≤ fork at electra
    have forkCases : fork = .pectra ∨ fork = .fusaka ∨ fork = .glamsterdam ∨
        fork = .hegota := by
      cases fork <;> simp_all (config := { decide := true })
      all_goals cases nextOk
    refine ⟨targetElectra, ?_⟩
    rcases forkCases with rfl | rfl | rfl | rfl
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      have data := (upgradeToFulu_spec upgraded).1
      simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
      obtain ⟨_, _, rfl⟩ := upgraded
      exact ⟨e₁, b₁, e₂, b₂, (ExitsLowered.of_data _ data).trans lowered⟩
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      have data := (upgradeToGloas_spec upgraded).1
      unfold upgradeToGloas at upgraded
      obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
      obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
      obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
      exact ⟨e₁, b₁, e₂, b₂, (ExitsLowered.of_data _ data).trans lowered⟩
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      obtain rfl := upgradeToHeze_ok_iff.mp upgraded
      exact ⟨e₁, b₁, e₂, b₂, (ExitsLowered.of_data _ (upgradeHezeFields_lists _).1).trans lowered⟩
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      obtain ⟨q₁, q₂, q₃, q₄⟩ := upgradeToPq_queues upgraded
      exact ⟨e₁.trans q₁, b₁.trans q₂, e₂.trans q₃, b₂.trans q₄,
        (upgradeToPq_exitsLowered upgraded).trans lowered⟩
  | case2 s notDue =>
    cases ok
    exact ⟨electra, rfl, rfl, rfl, rfl, ExitsLowered.of_data _ rfl⟩

/-- A slot from before PQ gives its PQ form, also when its upgrades reach PQ.

The slot's exits have their calls, and the upgrade to PQ only lowers exits to the current epoch.
-/
private theorem seatStep_slot_lt {x y : ForkedBeaconState preset}
    {advanced : BeaconState preset x.fork} (electra : .pectra ≤ x.fork) (early : x.fork < .pq)
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    (upgraded : processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y)
    (step : Step config checks x y) (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    (indexable : x.state.RegistryIndexable)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap) :
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  obtain ⟨calls, -, trace, covered, rates, -⟩ :=
    slot_indexedTrace electra early indexable exitCap exitRates advancedOk
  have consolidationFrame := slot_consolidationFrame electra early advancedOk
  obtain ⟨yElectra, e₁, b₁, e₂, b₂, lowered⟩ :=
    upgrades_crossing (s := ⟨x.fork, advanced⟩) electra upgraded
  have epoch : getCurrentEpoch y.state = getCurrentEpoch advanced := by
    simp only [getCurrentEpoch, processUpgrades_slot upgraded]
  have grows := (registryLifecycle_advanceSlot_atFork advancedOk).size_le
  refine ⟨calls, [], ?_, ?_, ?_, ?_, rates, by simp⟩
  · intro charge member
    obtain ⟨⟨old, i⟩, before, produced⟩ := List.mem_filterMap.mp member
    have found : x.state.validators.data[i]? = some old := by
      simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using before
    dsimp only at produced
    split at produced
    · cases produced
    · rename_i next after
      split at produced
      · rename_i assigned
        have conditions : old.exitEpoch = FAR_FUTURE_EPOCH ∧
            next.exitEpoch ≠ FAR_FUTURE_EPOCH := by simpa using assigned
        cases Option.some.inj produced
        have inside : i < advanced.validators.data.size :=
          Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 grows
        have middleFound : advanced.validators.data[i]? = some advanced.validators.data[i] := by
          simp [inside]
        obtain ⟨w, last, kept⟩ := lowered.validators i _ middleFound
        obtain rfl : w = next := Option.some.inj (last.symm.trans after)
        rcases kept with same | low
        · have pending : advanced.validators.data[i].exitEpoch ≠ FAR_FUTURE_EPOCH :=
            same ▸ conditions.2
          obtain ⟨called, present, index, callEpoch, amount⟩ :=
            covered i old _ found middleFound conditions.1 pending
          exact .inl ⟨called, by simpa using present, index,
            by rw [callEpoch, ← same], congrArg UInt64.toNat amount⟩
        · exact .inr (by rw [epoch]; exact low)
      · cases produced
  · rw [handoverCharges_of_lt step early]
    intro _ member
    cases member
  · rw [e₁, b₁]
    exact trace
  · have both := consolidationFrame
    have epochField := congrArg Prod.fst both
    have balanceField := congrArg (fun q => q.2.1) both
    change advanced.earliestConsolidationEpoch electra =
      x.state.earliestConsolidationEpoch electra at epochField
    change advanced.consolidationBalanceToConsume electra =
      x.state.consolidationBalanceToConsume electra at balanceField
    rw [e₂, b₂]
    change DepartureQueueTrace _ _ [] (advanced.earliestConsolidationEpoch electra)
      (advanced.consolidationBalanceToConsume electra)
    rw [epochField, balanceField]
    exact .nil _ _

/-- The PQ epoch case, as `SeatEpoch` proves it. -/
private def EpochSeats (config : Config) (checks : SignatureChecks) (fork : Fork)
    (pq : .pq ≤ fork) : Prop :=
  ∀ {s t : BeaconState preset fork}, s.RegistryIndexable → RecordsWellFormed config s pq →
    processEpoch config checks s = .ok t →
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      PqCoverage (getCurrentEpoch s).toNat s t (exits ++ consolidations) ∧
      HandoverCover (effectiveAtIndex s) s t consolidations ∧
      DepartureQueueTrace (s.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (s.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
        (t.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (t.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (s.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (consolidations.map (·.call))
        (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (t.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      (∀ called ∈ exits, exitChurnLimit config s = .ok called.call.rate) ∧
      (∀ called ∈ consolidations, getConsolidationChurnLimit config s = .ok called.call.rate)

/-- A slot at PQ gives its PQ form from the PQ epoch case.

The caching of the slot and the slot increment keep the registry, the records and both queues. -/
private theorem seatStep_slot_pq {x y : ForkedBeaconState preset}
    {advanced : BeaconState preset x.fork} (pq : .pq ≤ x.fork)
    (epochCase : EpochSeats (preset := preset) config checks x.fork pq)
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    (upgraded : processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y)
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    (indexable : x.state.RegistryIndexable) (wellFormed : RecordsWellFormed config x.state pq)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config x.state = .ok rate → rate.toNat ≤ cap) :
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochs : (getCurrentEpoch x.state).toNat ≤
      (getCurrentEpoch (run.result (config := config) (checks := checks))).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
  obtain ⟨_, epoched⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · rw [cachedEq] at epoched
    have cachedIndexable : (writes.apply x.state).RegistryIndexable := indexable
    have cachedFormed : RecordsWellFormed config (writes.apply x.state) pq :=
      ⟨wellFormed.unique, wellFormed.inRegistry, wellFormed.activated, wellFormed.counted⟩
    obtain ⟨exits, consolidations, covered, handed, exitTrace, consolidationTrace,
      exitCalls, consolidationCalls⟩ := epochCase cachedIndexable cachedFormed epoched
    apply seatStep_of_covers step electra targetElectra cap exitCap (exits := exits)
      (consolidations := consolidations)
    · exact covered.mono epochs (fun _ member => member)
    · exact handed
    · exact exitTrace
    · exact consolidationTrace
    · intro called member
      exact exitRates _ (exitCalls called member)
    · intro called member
      exact rates _ (consolidationCalls called member)
  · have kept : run.epoched = writes.apply x.state := same.trans cachedEq
    apply seatStep_of_covers step electra targetElectra cap exitCap (exits := [])
      (consolidations := [])
    · intro i old next before after _ assigned
      change ({ run.epoched with slot := run.next } : BeaconState preset x.fork).validators.data[i]?
        = some next at after
      simp only [kept] at after
      rw [before] at after
      cases after
      contradiction
    · apply HandoverCover.of_records
      intro sPq tPq v
      simp only [kept, getAttesterRecord?]
    · simp only [kept]
      exact .nil _ _
    · simp only [kept]
      exact .nil _ _
    · simp
    · simp

/-- A block at PQ gives its PQ form: its exits have their calls, and it keeps the records. -/
private theorem seatStep_block_pq {fork : Fork} {before after : BeaconState preset fork}
    (pq : .pq ≤ fork) (engine : ExecutionEngine preset fork)
    (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, before⟩ = false)
    (ok : applySignedBlock config checks engine before signed true = .ok after)
    (electra : .pectra ≤ fork) (cap exitCap : Nat)
    (indexable : before.RegistryIndexable)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config before = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config before = .ok rate → rate.toNat ≤ cap) :
    SeatStep (config := config) (x := ⟨fork, before⟩) (y := ⟨fork, after⟩) exitCap cap
      (.block engine signed due ok) electra electra := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨exits, consolidations, covered, handed, exitTrace, consolidationTrace,
    exitCalls, consolidationCalls⟩ := block_seats_pq pq indexable run.processedOk
  exact seatStep_of_covers _ electra electra cap exitCap
    (PqCoverage.of_coverage covered _) handed exitTrace consolidationTrace
    (fun called member => exitRates _ (exitCalls called member))
    (fun called member => rates _ (consolidationCalls called member))

/-- Every step from Electra gives its PQ form, given the PQ epoch case. -/
private theorem seatStep_of_epochSeats {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    (epochCase : ∀ pq : .pq ≤ x.fork, EpochSeats (preset := preset) config checks x.fork pq)
    (indexable : x.state.RegistryIndexable)
    (wellFormed : ∀ pq : .pq ≤ x.fork, RecordsWellFormed config x.state pq)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config x.state = .ok rate → rate.toNat ≤ cap) :
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  by_cases pq : .pq ≤ x.fork
  · cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      exact seatStep_slot_pq pq (epochCase pq) advancedOk upgraded _ electra targetElectra
        cap exitCap indexable (wellFormed pq) exitRates rates
    | block engine signed due ok =>
      exact seatStep_block_pq pq engine signed due ok electra cap exitCap indexable exitRates
        rates
  · have early := Nat.lt_of_not_le pq
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      exact seatStep_slot_lt electra early advancedOk upgraded _ targetElectra cap exitCap
        indexable exitRates
    | block engine signed due ok =>
      exact seatStep_of_lt _ electra targetElectra early cap exitCap indexable exitRates rates

/-- The PQ trace of a run from Electra, given the PQ epoch case. -/
private theorem run_seats_of_epochSeats {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (cap exitCap : Nat)
    (epochCase : ∀ (fork : Fork) (pq : .pq ≤ fork),
      EpochSeats (preset := preset) config checks fork pq)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    (records : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ pq : .pq ≤ u.fork, RecordsWellFormed config u.state pq)
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimit config u.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      (∀ charge ∈ tail.departureCharges,
        (∃ called ∈ exits ++ consolidations, called.index = some charge.index ∧
          called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
        charge.epoch ≤ (getCurrentEpoch y.state).toNat) ∧
      (∀ handover ∈ tail.handoverCharges, ∃ called ∈ consolidations,
        called.index = some handover.index ∧ called.call.epoch.toNat = handover.epoch ∧
          handover.amount ≤ called.call.amount.toNat ∧
          ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
            ∃ j : ValidatorIndex, called.call.amount.toNat ≤
              max (effectiveAtIndex u.state j).toNat
                (max preset.MIN_ACTIVATION_BALANCE.toNat
                  preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)) ∧
      (∃ epoch left, DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call)) epoch left) ∧
      (∃ epoch left, DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call)) epoch
          left) ∧
      (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) := by
  obtain ⟨exits, consolidations, matched, handed, exitTrace, consolidationTrace, exitBelow,
    consolidationBelow⟩ :=
    run_seats_of_steps tail electra cap exitCap fun step contained uElectra wElectra =>
      seatStep_of_epochSeats step uElectra wElectra cap exitCap (epochCase _)
        (indexable step contained) (records step contained) (exitRates step contained)
        (rates step contained uElectra)
  exact ⟨exits, consolidations, matched, handed, ⟨_, _, exitTrace⟩,
    ⟨_, _, consolidationTrace⟩, exitBelow, consolidationBelow⟩

/-- The departure calls of a run from Electra, at every fork, with the seat bookings of PQ.

A departure is matched to its call, or its exit is at most the current epoch of `y`.

From PQ the upgrade, the unseated entrants and the created-exited deposits write such exits.

A handover is matched to its replacer's booking, which is at least the holder's effective balance.

The booking is at most the larger of the entrant's effective balance at a step input and its cap.

The exit calls trace the exit queue of `x`, and the other calls trace its consolidation queue.

Each step from PQ starts with well-formed attester records. -/
theorem Run.departureCallTraces_seats {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (cap exitCap : Nat)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimit config u.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap)
    (records : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ pq : .pq ≤ u.fork, RecordsWellFormed config u.state pq) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      (∀ charge ∈ tail.departureCharges,
        (∃ called ∈ exits ++ consolidations, called.index = some charge.index ∧
          called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
        charge.epoch ≤ (getCurrentEpoch y.state).toNat) ∧
      (∀ handover ∈ tail.handoverCharges, ∃ called ∈ consolidations,
        called.index = some handover.index ∧ called.call.epoch.toNat = handover.epoch ∧
          handover.amount ≤ called.call.amount.toNat ∧
          ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
            ∃ j : ValidatorIndex, called.call.amount.toNat ≤
              max (effectiveAtIndex u.state j).toNat
                (max preset.MIN_ACTIVATION_BALANCE.toNat
                  preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)) ∧
      (∃ epoch left, DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call)) epoch left) ∧
      (∃ epoch left, DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call)) epoch
          left) ∧
      (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) :=
  run_seats_of_epochSeats tail electra cap exitCap
    (fun _ pq _ _ indexable wellFormed ok => epoch_seats_pq pq indexable wellFormed ok)
    indexable records exitRates rates

end EthLib.Consensus.DirectSafety
