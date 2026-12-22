module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqConsolidations
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# The exact booking epoch at the end of a run from PQ

From PQ every assigned exit stays the same.

So each departure charge of a run is the exit at the run's end.

So a consolidation source queued since the run's start exits at the end at its booking epoch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From PQ, every departure charge of a run is the exit at its end.**

The validator it names has an assigned exit at `y`, at the epoch of the charge. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_exit_of_pq
    {x y : ForkedBeaconState preset} (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    (charge : DepartureCharge) (member : charge ∈ tail.departureCharges) :
    ∃ v, y.state.validators.data[charge.index]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.exitEpoch.toNat = charge.epoch := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · obtain ⟨v, found, assigned, epoch⟩ := ih earlier
      -- From PQ a step keeps every assigned exit exactly.
      have middle := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      obtain ⟨w, foundLater, kept⟩ :=
        (RegistryLifecycle.chainStep_of_pq step.chainStep middle).validators charge.index v found
      have same := kept.exitEpoch assigned
      exact ⟨w, foundLater, same ▸ assigned, same ▸ epoch⟩
    · -- The last step's charge reads the exit of the step's output.
      obtain ⟨⟨old, i⟩, _, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · rename_i v found
        split at added
        · rename_i assigned
          cases Option.some.inj added
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at assigned
          exact ⟨v, found, assigned.2, rfl⟩
        · cases added

/-- **From PQ, a source queued since a run's start exits at the end at its booking epoch.**

Its booking is a call of the run's consolidation trace, as `firstExit_consolidationBooking` gives.

The index may be absent from `split`; if it is present there, its exit there is unset. -/
theorem _root_.EthLib.Consensus.Run.consolidationBooking_exit_of_pq
    {split fin : ForkedBeaconState preset} (tail : Run config checks split fin)
    (pq : .pq ≤ split.fork) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (i : Nat)
    (fresh : ∀ c ∈ (split.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
      c.sourceIndex.toNat ≠ i)
    (queued : ∃ c ∈ (fin.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
        (fork_le_of_chainSteps tail.chainSteps))).data.toList, c.sourceIndex.toNat = i) :
    ∃ (cons : List (IndexedDepartureCall preset config))
      (called : IndexedDepartureCall preset config),
      DepartureQueueTrace (split.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (split.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (cons.map (·.call))
        (fin.state.earliestConsolidationEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps)))
        (fin.state.consolidationBalanceToConsume (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))) ∧
      called ∈ cons ∧ called.index = some i ∧
      (∃ v, fin.state.validators.data[i]? = some v ∧ v.exitEpoch = called.call.epoch) ∧
      ∀ u, split.state.validators.data[i]? = some u → u.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨cons, called, trace, member, index, -, first, -⟩ :=
    tail.firstExit_consolidationBooking pq delay i fresh queued
  -- The booking is a departure charge of the run.
  have charged : (⟨i, called.call.epoch.toNat, called.call.amount.toNat⟩ : DepartureCharge) ∈
      tail.departureCharges := List.mem_of_find?_eq_some first
  refine ⟨cons, called, trace, member, index, ?_, fun u found => ?_⟩
  · obtain ⟨v, read, -, epoch⟩ := tail.departure_charge_exit_of_pq pq _ charged
    exact ⟨v, read, UInt64.toNat_inj.mp epoch⟩
  · -- An exit assigned at `split` is never charged, but the booking charges `i`.
    by_contra assigned
    exact tail.departure_charge_ne_of_assigned i u found assigned _ charged rfl

end EthLib.Consensus.DirectSafety
