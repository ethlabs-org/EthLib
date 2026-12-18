module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowBooking
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.RegistryKept
import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift

/-!
# Proofs: the Izar rewrite's cap discharges `drained` of the deep inflow's price

From `IZAR_FORK_EPOCH + UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`, no charged source has exit
`IZAR_FORK_EPOCH`, and with equal fork epochs every source in the split's registry is priced.

This is pq-orbit-swarm task 407. With distinct fork epochs, the Izar queue stays unpriced.
-/
@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A charged source of a run from genesis is unslashed, exits, and withdraws after `fin`.**

It withdraws by the epoch of `call`, which charges it. -/
theorem Run.pinInflowCharged_withdrawable {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {fin call : BeaconState preset .pq} (history : Run config checks g ⟨.pq, fin⟩) :
    ∀ i, pinInflowCharged call fin i → ∃ v,
      fin.validators.data[i]? = some v ∧ v.slashed = false ∧
      v.withdrawableEpoch.toNat ≤ (getCurrentEpoch call).toNat ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch fin).toNat < v.withdrawableEpoch.toNat := by
  have electraF : Fork.pectra ≤ Fork.pq := by decide
  have orderedF :=
    history.pendingConsolidationsOrdered genesis withdrawDelay (fun _ => delays.delay)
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

-- A charged source is unslashed and withdraws after `fin`, at or after the cap.
--
-- `Run.withdrawable_le_of_exit` bounds its withdrawable epoch by its exit plus the usual delay,
-- or by the cap. The cap is excluded, so the exit plus the delay passes the cap.
-- The usual delay is at most the unregistered one, so the exit passes the Izar fork epoch.
/-- **From the Izar rewrite's cap on, every charged source exits after the Izar fork epoch.**

The cap is `IZAR_FORK_EPOCH + UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`.

This holds whether the Izar and PQ fork epochs are equal or distinct. -/
theorem Run.pinInflowCharged_exit_gt_of_clamp {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {fin call : BeaconState preset .pq} (history : Run config checks g ⟨.pq, fin⟩)
    (clamped : config.IZAR_FORK_EPOCH.toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ (getCurrentEpoch fin).toNat) :
    ∀ i, pinInflowCharged call fin i → ∀ v, fin.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ config.IZAR_FORK_EPOCH.toNat < v.exitEpoch.toNat := by
  intro i chargedI v read
  obtain ⟨w, read', unslashed, -, assigned, after⟩ :=
    Run.pinInflowCharged_withdrawable genesis delays withdrawDelay history i chargedI
  obtain rfl : w = v := Option.some.inj (read'.symm.trans read)
  have usual := delays.delay
  refine ⟨assigned, ?_⟩
  rcases history.withdrawable_le_of_exit genesis i _ read' unslashed assigned with
    delayed | ⟨-, -, capped⟩
  · omega
  · omega

/-- **`drained` holds with no premise from the Izar rewrite's cap on.**

No charged source at `fin` has the Izar fork epoch as its exit.

It is the `drained` hypothesis of `Run.pinConsolidationInflow_le_bookings`. -/
theorem Run.pinInflowDrained_of_clamp {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {fin call : BeaconState preset .pq} (history : Run config checks g ⟨.pq, fin⟩)
    (clamped : config.IZAR_FORK_EPOCH.toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ (getCurrentEpoch fin).toNat) :
    ∀ i, pinInflowCharged call fin i → ∀ v, fin.validators.data[i]? = some v →
      v.exitEpoch ≠ config.IZAR_FORK_EPOCH := by
  intro i chargedI v read same
  have after :=
    (Run.pinInflowCharged_exit_gt_of_clamp genesis delays withdrawDelay history clamped i chargedI v
      read).2
  rw [same] at after
  exact Nat.lt_irrefl _ after

/-- **With the Izar and PQ fork epochs equal, every exit at the first PQ state is by Izar's.**

The step into PQ also crosses into Izar, which lowers each assigned exit to its epoch.

The upgrade to PQ then copies the validators (`Step.pqCrossing_exits_le`). -/
theorem Run.pqSplit_exits_le_of_eq (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {fin : BeaconState preset .pq} (history : Run config checks g ⟨.pq, fin⟩) :
    ∃ (split : BeaconState preset .pq) (_ : Run config checks g ⟨.pq, split⟩)
      (_ : Run config checks ⟨.pq, split⟩ ⟨.pq, fin⟩),
      ∀ (i : Nat) (w : Validator), split.validators.data[i]? = some w →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≤ config.IZAR_FORK_EPOCH := by
  have before : g.fork < .pq := by rw [genesis.phase0]; decide
  obtain ⟨x, p, toX, step, tail, -, early, reached⟩ :=
    Run.split_at_flip history (fun z => .pq ≤ z.fork) (Nat.not_le_of_lt before) (Nat.le_refl _)
  obtain ⟨-, crossed⟩ :=
    Step.pqCrossing_exits_le genesis toX step (Nat.lt_of_not_le early) reached
  -- Under equal fork epochs no state of the run is at Izar, so `x` is before it.
  have xEarly : x.fork < .izar := by
    have outside := toX.fork_ne_izar schedule genesis
    have belowPq : x.fork < .pq := Nat.lt_of_not_le early
    revert outside belowPq
    generalize x.fork = f
    cases f <;> decide
  obtain ⟨pFork, split⟩ := p
  obtain rfl : pFork = .pq := PinBranchDrift.eq_pq_of_le reached
  exact ⟨split, toX.snoc step, tail, crossed xEarly⟩

-- A charged source in the registry of `split` with an exit there keeps that exit to `fin`.
--
-- At `split` it is at most the Izar fork epoch, and from the cap on it is after it at `fin`.
-- With equal fork epochs the first PQ state is such a state (`Run.pqSplit_exits_le_of_eq`).
-- Then a charged source in `split`'s registry has no exit there.
/-- **Under the cap, task 536's priced sources are all the charged sources at the split.**

`split` is a state whose assigned exits are all at most the Izar fork epoch. -/
theorem Run.pinInflowPost_eq_of_clamp {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {split fin call : BeaconState preset .pq} (toSplit : Run config checks g ⟨.pq, split⟩)
    (tail : Run config checks ⟨.pq, split⟩ ⟨.pq, fin⟩)
    (clamped : config.IZAR_FORK_EPOCH.toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ (getCurrentEpoch fin).toNat)
    (crossed : ∀ (i : Nat) (w : Validator), split.validators.data[i]? = some w →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≤ config.IZAR_FORK_EPOCH) :
    let sources := ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset
    sources.filter (fun v =>
        (split.validators.data[v.toNat]?).map (·.exitEpoch) = some FAR_FUTURE_EPOCH) =
      sources.filter fun v => v.toNat < split.validators.data.size := by
  intro sources
  have history := toSplit.append tail
  have kept := Run.registryKept (Run.invariant genesis.invariant toSplit) tail
    (.inr (show Fork.izar ≤ Fork.pq by decide))
  refine Finset.filter_congr fun v member => ?_
  -- Each source in the queue's sources is charged.
  have chargedV : pinInflowCharged call fin v.toNat := by
    obtain ⟨e, inQueue, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    exact List.any_eq_true.mpr ⟨e, inQueue, by simp⟩
  constructor
  · intro unset
    obtain ⟨old, atSplit, -⟩ := Option.map_eq_some_iff.mp unset
    exact (Array.getElem?_eq_some_iff.mp atSplit).1
  · intro inside
    have atSplit := Array.getElem?_eq_getElem inside
    have unset : split.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH := by
      by_contra exited
      -- An exit at `split` is at most the Izar fork epoch, and the run keeps it to `fin`.
      have low := UInt64.le_iff_toNat_le.mp (crossed _ _ atSplit exited)
      obtain ⟨w, read, life⟩ := kept.life.validators _ _ atSplit
      have same := life.exitEpoch exited
      have after :=
        (Run.pinInflowCharged_exit_gt_of_clamp genesis delays withdrawDelay history clamped _
          chargedV w read).2
      rw [same] at after
      omega
    rw [atSplit]
    exact congrArg some unset

end EthLib.Consensus.Models.Network
