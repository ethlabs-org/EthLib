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
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ 2 * 10 ^ 17)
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

/-- **Past the horizon the carries at a split need no premise.**

Take a PQ state `x` that a run from genesis reaches, such as the first PQ state, and a later split.

A booking at the split lands at `epoch(split) + 1 + MAX_SEED_LOOKAHEAD`.

When that is past `x`'s queue epoch, `PinInheritedCarries`' bound holds for that queue. -/
theorem Run.pinCarries_past_horizon {g x : ForkedBeaconState preset}
    {split : BeaconState preset fork} (genesis : Genesis config checks g) (caps : CapOrder preset)
    (order : ExitChurnOrder config)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ 2 * 10 ^ 17)
    (pqx : .pq ≤ x.fork) (pq : .pq ≤ fork) (toX : Run config checks g x)
    (tail : Run config checks x ⟨fork, split⟩) :
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pqx
    let electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
    let opens := (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat
    ((x.state.earliestExitEpoch ex).toNat < opens →
      opens ≤ (split.earliestExitEpoch electra).toNat →
        (split.exitBalanceToConsume electra).toNat ≤ pinExitChurn config preset) ∧
    ((x.state.earliestConsolidationEpoch ex).toNat < opens →
      opens ≤ (split.earliestConsolidationEpoch electra).toNat →
        (split.consolidationBalanceToConsume electra).toNat ≤
          pinConsolidationChurn config preset) := by
  intro ex electra opens
  obtain ⟨exitMoved, -, consolidationMoved, -⟩ :=
    Run.pinCarries_drain genesis caps order fits pqx toX tail
  exact ⟨fun past opened => exitMoved (Nat.lt_of_lt_of_le past opened),
    fun past opened => consolidationMoved (Nat.lt_of_lt_of_le past opened)⟩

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
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ 2 * 10 ^ 17)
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

/-! ### No constant caps the carry that the first PQ state inherits

From Gloas the exit churn reads the total with no `MAX_PER_EPOCH_*` cap (`getExitChurnLimit`).

So does the consolidation churn (`getConsolidationChurnLimit`), as EIP-8061 specifies.

The Gloas and Heze upgrades carry both queues, so a Heze booking can set the carry at `p`.

Each check below reads one formula on mainnet, one increment past `pinCoreTotal`'s churn. -/

/-- The exit churn of a Gloas total of 67,141,632 ETH is 2,049 ETH, above 2,048 ETH. -/
theorem pinGloasExitChurn_past :
    (roundToIncrement Preset.mainnet (max Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      ((67141632 * 10 ^ 9 : UInt64) / Config.mainnet.CHURN_LIMIT_QUOTIENT_GLOAS))).toNat =
      2049 * 10 ^ 9 ∧ pinExitChurn Config.mainnet Preset.mainnet < 2049 * 10 ^ 9 := by
  decide

/-- The consolidation churn of a Gloas total of 67,174,400 ETH is 1,025 ETH, above 1,024 ETH. -/
theorem pinGloasConsolidationChurn_past :
    (roundToIncrement Preset.mainnet
      ((67174400 * 10 ^ 9 : UInt64) / Config.mainnet.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat =
      1025 * 10 ^ 9 ∧ pinConsolidationChurn Config.mainnet Preset.mainnet < 1025 * 10 ^ 9 := by
  decide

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
