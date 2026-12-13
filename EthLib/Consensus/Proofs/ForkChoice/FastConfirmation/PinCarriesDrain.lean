module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPostBookings
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats

/-!
# The backlogs from before PQ drain

From PQ a departure queue's carry fits one churn at `pinCoreTotal` once its epoch has moved.

So `PinInheritedCarries` needs a premise only at the first PQ state, `PinUpgradeCarries`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **From PQ, each departure queue drains its carry to one churn once its epoch moves.**

Take a run from a PQ state `x` that a run from genesis reaches, to `y`.

A queue whose epoch the run moved carries at most one churn at `pinCoreTotal` at `y`.

A queue whose epoch the run kept carries at most what it carried at `x`. -/
theorem Run.pinCarries_drain {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (order : ExitChurnOrder config)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat ≤ 2 * 10 ^ 17)
    (pq : .pq ≤ x.fork) (toX : Run config checks g x) (tail : Run config checks x y) :
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    let ey : .pectra ≤ y.fork :=
      Nat.le_trans (Nat.le_trans (by decide) pq) (fork_le_of_chainSteps tail.chainSteps)
    ((x.state.earliestExitEpoch ex).toNat < (y.state.earliestExitEpoch ey).toNat →
        (y.state.exitBalanceToConsume ey).toNat ≤ pinExitChurn config preset) ∧
      ((y.state.earliestExitEpoch ey).toNat ≤ (x.state.earliestExitEpoch ex).toNat →
        (y.state.exitBalanceToConsume ey).toNat ≤ (x.state.exitBalanceToConsume ex).toNat) ∧
      ((x.state.earliestConsolidationEpoch ex).toNat <
          (y.state.earliestConsolidationEpoch ey).toNat →
        (y.state.consolidationBalanceToConsume ey).toNat ≤ pinConsolidationChurn config preset) ∧
      ((y.state.earliestConsolidationEpoch ey).toNat ≤
          (x.state.earliestConsolidationEpoch ex).toNat →
        (y.state.consolidationBalanceToConsume ey).toNat ≤
          (x.state.consolidationBalanceToConsume ex).toNat) := by
  intro ex ey
  -- Each step of the run reads a total of at most `pinCoreTotal`.
  have stepTotals {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : tail.Contains step) :
      ∀ total, getTotalActiveBalance a.state = .ok total →
        total.toNat ≤ (pinCoreTotal config preset).toNat := by
    obtain ⟨pre, -, -⟩ := tail.contains_split step member
    exact fun _ ok => pinCoreTotal_bounds genesis caps fits
      (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)) (toX.append pre) ok
  obtain ⟨exitsBefore, exitsAfter, consolidations, -, exitCases, consolidationTrace, exitRates,
      consolidationRates⟩ :=
    DirectSafety.Run.departureCallTraces_seatsLowered tail ex
      (consolidationCapAt config preset (pinCoreTotal config preset))
      (exitCapAt config preset (pinCoreTotal config preset))
      (fun step member => by
        obtain ⟨pre, -, -⟩ := tail.contains_split step member
        exact (Run.invariant genesis.invariant (toX.append pre)).registryIndexable)
      (fun _ member _ computed => exitChurnLimit_le_exitCapAt order (stepTotals member) computed)
      (fun _ member _ _ computed =>
        consolidationChurnLimit_le_capAt order (stepTotals member) computed)
  -- The run starts at PQ, so one exit trace runs from `x` to `y`.
  obtain ⟨-, empty, exitTrace⟩ := exitCases.resolve_right fun ⟨early, _⟩ =>
    absurd (Nat.lt_of_lt_of_le early pq) (Nat.lt_irrefl _)
  subst empty
  have exitCap : exitCapAt config preset (pinCoreTotal config preset) =
      pinExitChurn config preset := rfl
  have consolidationCap : consolidationCapAt config preset (pinCoreTotal config preset) =
      pinConsolidationChurn config preset := rfl
  refine ⟨fun moved => ?_, fun kept => exitTrace.left_le_of_kept kept, fun moved => ?_,
    fun kept => consolidationTrace.left_le_of_kept kept⟩
  · rw [← exitCap]
    exact exitTrace.left_le_of_moved _ (by simpa using exitRates) moved
  · rw [← consolidationCap]
    exact consolidationTrace.left_le_of_moved _ (by simpa using consolidationRates) moved

/-- **An assumption on runs: the departure queues' carries at the first PQ state.**

Take the first PQ state `p` that a run from genesis reaches, by a step from a state before PQ.

A queue may open no earlier than the epoch that a booking at `p` would land in.

Then its carry fits one churn at `pinCoreTotal`.

It is open: `p` carries the Heze queues, set at a total that nothing from PQ bounds. -/
def PinUpgradeCarries (config : Config) (checks : SignatureChecks)
    (g : ForkedBeaconState preset) : Prop :=
  ∀ (x p : ForkedBeaconState preset), Nonempty (Run config checks g x) → x.fork < .pq →
    Step config checks x p → ∀ (pq : .pq ≤ p.fork),
    let electra : .pectra ≤ p.fork := Nat.le_trans (by decide) pq
    let opens := (getCurrentEpoch p.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat
    (opens ≤ (p.state.earliestExitEpoch electra).toNat →
      (p.state.exitBalanceToConsume electra).toNat ≤ pinExitChurn config preset) ∧
    (opens ≤ (p.state.earliestConsolidationEpoch electra).toNat →
      (p.state.consolidationBalanceToConsume electra).toNat ≤ pinConsolidationChurn config preset)

/-- **`PinUpgradeCarries` gives `PinInheritedCarries`.**

A run from genesis to a split from PQ passes its first PQ state `p`.

A queue still at `p`'s epoch carries no more than at `p`, where the premise bounds the carry.

A queue whose epoch moved since `p` drains to one churn (`Run.pinCarries_drain`). -/
theorem PinInheritedCarries.of_upgrade {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (order : ExitChurnOrder config)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat ≤ 2 * 10 ^ 17)
    (upgrade : PinUpgradeCarries config checks g) :
    PinInheritedCarries (fork := fork) config checks g := by
  intro pq split ⟨run⟩
  have before : g.fork < .pq := by rw [genesis.phase0]; decide
  obtain ⟨x, p, toX, step, tail, -, early, late⟩ :=
    Run.split_at_flip run (fun z => .pq ≤ z.fork) (Nat.not_le_of_lt before) pq
  have early' : x.fork < .pq := Nat.lt_of_not_le early
  obtain ⟨exitP, consolidationP⟩ := upgrade x p ⟨toX⟩ early' step late
  obtain ⟨exitMoved, exitKept, consolidationMoved, consolidationKept⟩ :=
    Run.pinCarries_drain genesis caps order fits late (toX.snoc step) tail
  -- The split's booking epoch is at least `p`'s, so the premise at `p` applies.
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  change (getCurrentEpoch p.state).toNat ≤ (getCurrentEpoch split).toNat at later
  refine ⟨fun opens => ?_, fun opens => ?_⟩
  · by_cases moved : (p.state.earliestExitEpoch (Nat.le_trans (by decide) late)).toNat <
        (split.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
    · exact exitMoved moved
    · have kept := exitKept (Nat.le_of_not_lt moved)
      exact Nat.le_trans kept (exitP (by omega))
  · by_cases moved :
        (p.state.earliestConsolidationEpoch (Nat.le_trans (by decide) late)).toNat <
          (split.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat
    · exact consolidationMoved moved
    · have kept := consolidationKept (Nat.le_of_not_lt moved)
      exact Nat.le_trans kept (consolidationP (by omega))

/-- `PinInheritedCarries` gives `PinUpgradeCarries`.

PQ is the last fork, so the first PQ state is one of its splits. -/
theorem PinUpgradeCarries.of_inherited {g : ForkedBeaconState preset}
    (carries : PinInheritedCarries (fork := .pq) config checks g) :
    PinUpgradeCarries config checks g := by
  rintro x ⟨pFork, p⟩ ⟨toX⟩ - step pq
  obtain rfl : pFork = .pq := PinBranchDrift.eq_pq_of_le pq
  exact carries pq p ⟨toX.snoc step⟩

/-! ### Illustrations of the drain

Each `churnQueue` call below reads an inherited carry of 5 above the rate 2 of a later booking.
-/

/-- A booking that keeps the epoch spends from the carry and can leave more than its own rate.

So the wrong reading that every booking from PQ leaves at most its churn fails: 4 is above 2. -/
theorem pinDrain_kept_carry : churnQueue 10 6 2 5 1 = .ok (10, 4) := rfl

/-- A booking that moves the epoch leaves at most its rate: 8 takes epochs 10 to 12 and leaves 1.
-/
theorem pinDrain_moved_carry : churnQueue 10 6 2 5 8 = .ok (12, 1) := rfl

end EthLib.Consensus.Models.Network
