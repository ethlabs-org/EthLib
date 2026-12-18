module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.HandoverBooking
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames

/-!
# The departure calls of a step, from Izar

A step's departures are each matched to a call of the queues, or to an exit outside the queue.

Such an exit is the Izar fork epoch, to which the upgrade to Izar lowers it.

It is at most the current epoch of the step's output.

On the ring no step books a seat.

On the ring the attesting set update pays entry from its own budget.

So the handovers of the retired seat pass have no counterpart.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The departure calls of one step, in the PQ form.

A departure is matched to its call, or exits at the Izar fork epoch, at most the output's epoch.

Both queues are traced from the input to the output. -/
private def SeatStep (exitCap cap : Nat) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) : Prop :=
  ∃ exits consolidations : List (IndexedDepartureCall preset config),
    (∀ charge ∈ step.departureCharges,
      (∃ called ∈ exits ++ consolidations, called.index = some charge.index ∧
        called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
      (charge.epoch ≤ (getCurrentEpoch y.state).toNat ∧
        charge.epoch = config.IZAR_FORK_EPOCH.toNat)) ∧
    DepartureQueueTrace (x.state.earliestExitEpoch electra)
      (x.state.exitBalanceToConsume electra) (exits.map (·.call))
      (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
    DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
      (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
      (y.state.earliestConsolidationEpoch targetElectra)
      (y.state.consolidationBalanceToConsume targetElectra) ∧
    (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
    (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap)

/-- A departure has its call, or an exit outside the queue.

That exit is the Izar fork epoch, at most a bound.

It is departure coverage up to the exits that the upgrade to Izar lowers to its epoch. -/
private def PqCoverage {f h : Fork} (bound : Nat) (s : BeaconState preset f)
    (t : BeaconState preset h) (calls : List (IndexedDepartureCall preset config)) : Prop :=
  ∀ i old next, s.validators.data[i]? = some old → t.validators.data[i]? = some next →
    old.exitEpoch = FAR_FUTURE_EPOCH → next.exitEpoch ≠ FAR_FUTURE_EPOCH →
    (∃ called ∈ calls, called.index = some i ∧ called.call.epoch = next.exitEpoch ∧
      called.call.amount = old.effectiveBalance) ∨
    (next.exitEpoch.toNat ≤ bound ∧ next.exitEpoch = config.IZAR_FORK_EPOCH)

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
  · exact .inr ⟨low.1.trans le, low.2⟩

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

/-- A step gives its PQ form from its cover, its traces and its rates. -/
private theorem seatStep_of_covers {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    {exits consolidations : List (IndexedDepartureCall preset config)}
    (covered : PqCoverage (getCurrentEpoch y.state).toNat x.state y.state
      (exits ++ consolidations))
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
  refine ⟨exits, consolidations, ?_, exitTrace, consolidationTrace, exitRates,
    consolidationRates⟩
  intro charge member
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
      · exact .inr ⟨low.1, congrArg UInt64.toNat low.2⟩
    · cases produced

end EthLib.Consensus.DirectSafety
