module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites

/-!
# Seat bookings in the consolidation queue

From PQ a validator joins the attesting set through `moveToAttestingSet`, which books its seat
balance in the consolidation queue.

In a handover, `replaceAttestingValidator` also ends the first attester record of the replaced
holder at the epoch of that booking.

It is the only writer of an attester record's exit epoch.

So a handover shows in the states as a first record whose exit epoch goes from the far future to
a finite epoch, as a departure shows in the registry.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A handover: a seat holder whose first attester record gains an exit epoch. -/
structure HandoverCharge where
  /-- The position of the replaced holder in the registry. -/
  index : Nat
  /-- The exit epoch that its first record gains. -/
  epoch : Nat
  /-- Its effective balance before the step, in Gwei. -/
  amount : Nat

/-- The handover charges of one step: one per validator whose first attester record has exit
epoch `FAR_FUTURE_EPOCH` before the step and a finite one after it.

Both states are at PQ, or the step charges no handover.

A charge reads the effective balance before the step. -/
def _root_.EthLib.Consensus.Step.handoverCharges {x y : ForkedBeaconState preset}
    (_step : Step config checks x y) : List HandoverCharge :=
  if before : .pq ≤ x.fork then
    if after : .pq ≤ y.fork then
      (getAttesterIndices x.state before).filterMap fun index =>
        match getAttesterRecord? x.state before index, getAttesterRecord? y.state after index with
        | some old, some next =>
          if old.attesterExitEpoch == FAR_FUTURE_EPOCH &&
              next.attesterExitEpoch != FAR_FUTURE_EPOCH then
            some ⟨index.toNat, next.attesterExitEpoch.toNat,
              ((x.state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0⟩
          else none
        | _, _ => none
    else []
  else []

/-- The handover charges of a run, step by step in order. -/
def _root_.EthLib.Consensus.Run.handoverCharges {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → List HandoverCharge
  | _, .nil => []
  | _, .snoc pre step => pre.handoverCharges ++ step.handoverCharges

/-- The departure calls of one step, in the PQ form.

A departure is matched to its call, or its exit is at most the current epoch of the output.
A handover is matched to its replacer's booking in the consolidation queue.
Both queues are traced from the input to the output. -/
private def SeatStep (exitCap cap : Nat) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) : Prop :=
  ∃ exits consolidations : List (IndexedDepartureCall preset config),
    (∀ charge ∈ step.departureCharges,
      (∃ called ∈ exits ++ consolidations, called.index = some charge.index ∧
        called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
      charge.epoch ≤ (getCurrentEpoch y.state).toNat) ∧
    (∀ handover ∈ step.handoverCharges, ∃ called ∈ consolidations,
      called.index = some handover.index ∧ called.call.epoch.toNat = handover.epoch ∧
        handover.amount ≤ called.call.amount.toNat) ∧
    DepartureQueueTrace (x.state.earliestExitEpoch electra)
      (x.state.exitBalanceToConsume electra) (exits.map (·.call))
      (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
    DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
      (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
      (y.state.earliestConsolidationEpoch targetElectra)
      (y.state.consolidationBalanceToConsume targetElectra) ∧
    (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
    (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap)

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
          handover.amount ≤ called.call.amount.toNat) ∧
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
      · obtain ⟨called, present, paired⟩ := firstHandovers handover earlier
        exact ⟨called, List.mem_append_left _ present, paired⟩
      · obtain ⟨called, present, paired⟩ := lastHandovers handover latest
        exact ⟨called, List.mem_append_right _ present, paired⟩
    · simpa only [List.map_append] using firstExitTrace.append lastExitTrace
    · simpa only [List.map_append] using firstConsolidationTrace.append lastConsolidationTrace
    · intro called member
      exact (List.mem_append.mp member).elim (firstExitRates called) (lastExitRates called)
    · intro called member
      exact (List.mem_append.mp member).elim
        (firstConsolidationRates called) (lastConsolidationRates called)

end EthLib.Consensus.DirectSafety
