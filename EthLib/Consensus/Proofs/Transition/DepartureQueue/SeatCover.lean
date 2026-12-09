module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HandoverBooking
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames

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
        handover.amount ≤ called.call.amount.toNat ∧
        ∃ j : ValidatorIndex, called.call.amount.toNat ≤ max (effectiveAtIndex x.state j).toNat
          (max preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)) ∧
    DepartureQueueTrace (x.state.earliestExitEpoch electra)
      (x.state.exitBalanceToConsume electra) (exits.map (·.call))
      (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
    DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
      (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
      (y.state.earliestConsolidationEpoch targetElectra)
      (y.state.consolidationBalanceToConsume targetElectra) ∧
    (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
    (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap)

/-- From PQ, a departure has its call, or an exit at most a bound: an exit outside the queue.

It is departure coverage up to the exits that PQ writes at the current epoch or lower. -/
private def PqCoverage {f h : Fork} (bound : Nat) (s : BeaconState preset f)
    (t : BeaconState preset h) (calls : List (IndexedDepartureCall preset config)) : Prop :=
  ∀ i old next, s.validators.data[i]? = some old → t.validators.data[i]? = some next →
    old.exitEpoch = FAR_FUTURE_EPOCH → next.exitEpoch ≠ FAR_FUTURE_EPOCH →
    (∃ called ∈ calls, called.index = some i ∧ called.call.epoch = next.exitEpoch ∧
      called.call.amount = old.effectiveBalance) ∨ next.exitEpoch.toNat ≤ bound

private theorem PqCoverage.of_coverage {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {calls : List (IndexedDepartureCall preset config)}
    (covered : DepartureCoverage s t calls) (bound : Nat) : PqCoverage bound s t calls :=
  fun i old next before after unset assigned =>
    .inl (covered i old next before after unset assigned)

private theorem PqCoverage.mono {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {calls more : List (IndexedDepartureCall preset config)}
    {bound later : Nat} (covered : PqCoverage bound s t calls) (le : bound ≤ later)
    (sub : calls ⊆ more) : PqCoverage later s t more := by
  intro i old next before after unset assigned
  rcases covered i old next before after unset assigned with ⟨called, member, paired⟩ | low
  · exact .inl ⟨called, sub member, paired⟩
  · exact .inr (low.trans le)

/-- Coverage composes while assigned exits and the effective balances of unassigned ones stay. -/
private theorem PqCoverage.append {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    {first second : List (IndexedDepartureCall preset config)} {bound : Nat}
    (one : PqCoverage bound s t first) (two : PqCoverage bound t u second)
    (lifeOne : RegistryLifecycle s t) (lifeTwo : RegistryLifecycle t u)
    (balances : ∀ (i : Nat) (old next : Validator), s.validators.data[i]? = some old →
      t.validators.data[i]? = some next → old.exitEpoch = FAR_FUTURE_EPOCH →
      next.effectiveBalance = old.effectiveBalance) :
    PqCoverage bound s u (first ++ second) := by
  intro i old last before after unset assigned
  obtain ⟨middle, middleFound, _⟩ := lifeOne.validators i old before
  by_cases pending : middle.exitEpoch = FAR_FUTURE_EPOCH
  · rcases two i middle last middleFound after pending assigned with
      ⟨called, member, index, epoch, amount⟩ | low
    · exact .inl ⟨called, List.mem_append_right _ member, index, epoch,
        amount.trans (balances i old middle before middleFound unset)⟩
    · exact .inr low
  · obtain ⟨later, laterFound, kept⟩ := lifeTwo.validators i middle middleFound
    have same := Option.some.inj (laterFound.symm.trans after)
    subst later
    rcases one i old middle before middleFound unset pending with
      ⟨called, member, index, epoch, amount⟩ | low
    · exact .inl ⟨called, List.mem_append_left _ member, index,
        epoch.trans (kept.exitEpoch pending).symm, amount⟩
    · exact .inr (by rw [kept.exitEpoch pending]; exact low)

/-- From PQ, a seat holder whose first record gains an exit has a booking of its replacer.

Any change of a first record's exit to a finite epoch is a handover: the booking carries the
replaced holder's index, the epoch it books, and an amount at least `effective` of the holder. -/
private def HandoverCover {f h : Fork} (effective : ValidatorIndex → Gwei)
    (s : BeaconState preset f) (t : BeaconState preset h)
    (calls : List (IndexedDepartureCall preset config)) : Prop :=
  ∀ (sPq : .pq ≤ f) (tPq : .pq ≤ h) (v : ValidatorIndex) (next : AttesterRecord),
    getAttesterRecord? t tPq v = some next → next.attesterExitEpoch ≠ FAR_FUTURE_EPOCH →
    (getAttesterRecord? s sPq v).map (·.attesterExitEpoch) ≠ some next.attesterExitEpoch →
    ∃ called ∈ calls, called.index = some v.toNat ∧
      called.call.epoch = next.attesterExitEpoch ∧ effective v ≤ called.call.amount ∧
      -- The booking is the entrant's seat balance, at most its effective balance or its cap.
      ∃ j : ValidatorIndex, called.call.amount.toNat ≤ max (effective j).toNat
        (max preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)

private theorem HandoverCover.of_records {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (effective : ValidatorIndex → Gwei)
    (same : ∀ (sPq : .pq ≤ f) (tPq : .pq ≤ h) (v : ValidatorIndex),
      getAttesterRecord? t tPq v = getAttesterRecord? s sPq v) :
    HandoverCover (config := config) effective s t [] := by
  intro sPq tPq v next found _ different
  rw [same sPq tPq v] at found
  exact absurd (by rw [found]; rfl) different

private theorem HandoverCover.mono {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {effective other : ValidatorIndex → Gwei}
    {calls more : List (IndexedDepartureCall preset config)}
    (covered : HandoverCover effective s t calls) (same : ∀ v, other v = effective v)
    (sub : calls ⊆ more) : HandoverCover other s t more := by
  intro sPq tPq v next found finite different
  obtain ⟨called, member, index, epoch, amount, j, entrant⟩ :=
    covered sPq tPq v next found finite different
  exact ⟨called, sub member, index, epoch, (same v) ▸ amount, j, (same j) ▸ entrant⟩

/-- Covers compose at one fork from PQ: the middle record tells which of the two writes it. -/
private theorem HandoverCover.append {f : Fork} {s t u : BeaconState preset f}
    {effective : ValidatorIndex → Gwei} {first second : List (IndexedDepartureCall preset config)}
    (one : HandoverCover effective s t first) (two : HandoverCover effective t u second) :
    HandoverCover effective s u (first ++ second) := by
  intro sPq tPq v next found finite different
  by_cases middle : (getAttesterRecord? t sPq v).map (·.attesterExitEpoch) =
    some next.attesterExitEpoch
  · obtain ⟨record, recordFound, recordExit⟩ := Option.map_eq_some_iff.mp middle
    obtain ⟨called, member, index, epoch, rest⟩ :=
      one sPq sPq v record recordFound (recordExit ▸ finite) (recordExit ▸ different)
    exact ⟨called, List.mem_append_left _ member, index, epoch.trans recordExit, rest⟩
  · obtain ⟨called, member, index, epoch, rest⟩ := two sPq tPq v next found finite middle
    exact ⟨called, List.mem_append_right _ member, index, epoch, rest⟩

/-- A step from PQ gives its PQ form from its two covers, its traces and its rates. -/
private theorem seatStep_of_covers {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    {exits consolidations : List (IndexedDepartureCall preset config)}
    (covered : PqCoverage (getCurrentEpoch y.state).toNat x.state y.state
      (exits ++ consolidations))
    (handed : HandoverCover (effectiveAtIndex x.state) x.state y.state consolidations)
    (exitTrace : DepartureQueueTrace (x.state.earliestExitEpoch electra)
      (x.state.exitBalanceToConsume electra) (exits.map (·.call))
      (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra))
    (consolidationTrace : DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
      (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
      (y.state.earliestConsolidationEpoch targetElectra)
      (y.state.consolidationBalanceToConsume targetElectra))
    (exitRates : ∀ called ∈ exits, called.call.rate.toNat ≤ exitCap)
    (consolidationRates : ∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) :
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  refine ⟨exits, consolidations, ?_, ?_, exitTrace, consolidationTrace, exitRates,
    consolidationRates⟩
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
        rcases covered i old next found after conditions.1 conditions.2 with
          ⟨called, present, index, epoch, amount⟩ | low
        · exact .inl ⟨called, present, index, congrArg UInt64.toNat epoch,
            congrArg UInt64.toNat amount⟩
        · exact .inr low
      · cases produced
  · intro handover member
    unfold Step.handoverCharges at member
    split at member
    · rename_i xPq
      split at member
      · rename_i yPq
        obtain ⟨v, -, produced⟩ := List.mem_filterMap.mp member
        split at produced
        · rename_i old next oldFound nextFound
          split at produced
          · rename_i changed
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at changed
            cases Option.some.inj produced
            obtain ⟨called, present, index, epoch, amount, entrant⟩ :=
              handed xPq yPq v next nextFound changed.2
                (by rw [oldFound]; simp only [Option.map_some]; intro same
                    exact changed.2 (Option.some.inj same ▸ changed.1))
            refine ⟨called, present, index, congrArg UInt64.toNat epoch, ?_, entrant⟩
            have read : ((x.state.validators.data[v.toNat]?).map
                (·.effectiveBalance.toNat)).getD 0 = (effectiveAtIndex x.state v).toNat := by
              unfold effectiveAtIndex
              cases x.state.validators.data[v.toNat]? <;> rfl
            rw [read]
            exact UInt64.le_iff_toNat_le.mp amount
          · cases produced
        · cases produced
      · cases member
    · cases member

end EthLib.Consensus.DirectSafety
