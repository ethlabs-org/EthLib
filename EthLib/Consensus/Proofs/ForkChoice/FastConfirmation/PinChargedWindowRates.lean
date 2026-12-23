module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedWindowWidth
public import EthLib.Consensus.Proofs.DirectSafety.GloasChurn

/-!
# The charged sources' window at the churn of a total bound

From Gloas, a successful consolidation churn reads the state's total active balance.

It is that total's rounded share, which grows with the total.

So a bound `T` on every total read along the run bounds every churn by its share at `T`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety DirectSafety.Apriori

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- From Gloas, a successful consolidation churn has read a total active balance. -/
theorem consolidationChurnLimit_total_of_gloas {f : Fork} {s : BeaconState preset f}
    (gloas : .glamsterdam ≤ f) {rate : Gwei}
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    ∃ total, getTotalActiveBalance s = .ok total := by
  simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, bind_ok_iff] at computed
  obtain ⟨total, read, -⟩ := computed
  exact ⟨total, read⟩

/-- **At any call epoch, the bookings fit the window's width at the churn of a total bound `T`.**

Every successful total active balance read at a step's input of the run is at most `T`.

It is `Run.pinChargedWindowWidth_le` at `C = gloasConsolidationChurn preset config T`. -/
theorem Run.pinChargedWindowWidth_totals_le (pq : .pq ≤ fork) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (fits : config.UpgradeDelayFits)
    {split fin : BeaconState preset fork} (history : Run config checks g ⟨fork, split⟩)
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (T M : Nat)
    (totals : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ total : Gwei,
        getTotalActiveBalance u.state = .ok total → total.toNat ≤ T)
    (amounts : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat → charge.amount ≤ M) :
    ∃ booked : ValidatorIndex → ℕ,
      PinPostBooked config checks run ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset
        booked ∧
      ((getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          ((getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) = 0 →
        stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset = 0) ∧
      stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset ≤
        M + ((getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          ((getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) *
            gloasConsolidationChurn preset config T +
          consolidationCarryExcess (gloasConsolidationChurn preset config T) split :=
  Run.pinChargedWindowWidth_le pq genesis fits history call run empty delay
    (gloasConsolidationChurn preset config T) M
    (fun {u _} step contained rate computed => by
      -- Each step's input is at the run's fork or later, so from Gloas.
      obtain ⟨pre, -, -⟩ := run.contains_split step contained
      have gloas : .glamsterdam ≤ u.fork :=
        Nat.le_trans (Nat.le_trans (by decide) pq) (fork_le_of_chainSteps pre.chainSteps)
      -- The churn read a total, its share at that total is the churn, and the share grows.
      obtain ⟨total, read⟩ := consolidationChurnLimit_total_of_gloas gloas computed
      rw [consolidationChurnLimit_eq_gloasConsolidationChurn gloas read computed]
      exact gloasConsolidationChurn_mono (totals step contained total read))
    amounts

end EthLib.Consensus.Models.Network
