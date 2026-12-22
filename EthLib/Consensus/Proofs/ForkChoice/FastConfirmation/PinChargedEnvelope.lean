module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedCarry

/-!
# The charged sources' window from bounds at each step

`Run.pinChargedSpend_carryExcess_le` takes a rate cap and a bound on each charge's amount.

A charge's amount is an effective balance at the input of its step.

Each consolidation churn is at most the cap at a total that bounds the step's total.

So bounds on the totals and the effective balances at each step's input give both.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A departure charge of a run is an effective balance at the input of one of its steps. -/
private theorem Run.departureCharge_amount_at {x y : ForkedBeaconState preset}
    (run : Run config checks x y) {charge : DepartureCharge}
    (member : charge ∈ run.departureCharges) :
    ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), run.Contains step ∧
      ∃ (i : Nat) (old : Validator), u.state.validators.data[i]? = some old ∧
        charge.amount = old.effectiveBalance.toNat := by
  induction run with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · obtain ⟨u, w, inner, contained, rest⟩ := ih earlier
      exact ⟨u, w, inner, .earlier contained step, rest⟩
    · obtain ⟨⟨old, i⟩, present, produced⟩ := List.mem_filterMap.mp latest
      have found : _ = some old := List.mem_zipIdx_iff_getElem?.mp present
      rw [Array.getElem?_toList] at found
      dsimp only at produced
      split at produced
      · cases produced
      · split at produced
        · cases Option.some.inj produced
          exact ⟨_, _, step, .last pre step, i, old, found, rfl⟩
        · cases produced

/-- **The charged sources of `fin`'s queue fit one window at a churn cap from a total bound.**

At each step's input, a successful total is at most `T` and each effective balance at most `M`.

The bound is `M + (H - c) * consolidationCapAt config preset T + consolidationCarryExcess`. -/
theorem Run.pinChargedEnvelope_le (pq : .pq ≤ fork) {split fin : BeaconState preset fork}
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (invariant : PendingConsolidationInvariant config fin) (order : ExitChurnOrder config)
    (T : Gwei) (M : Nat)
    (totals : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ total : Gwei,
        getTotalActiveBalance u.state = .ok total → total.toNat ≤ T.toNat)
    (effective : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ (i : Nat) (v : Validator),
        u.state.validators.data[i]? = some v → v.effectiveBalance.toNat ≤ M)
    (c H : Nat)
    (window : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
        c < charge.epoch ∧ charge.epoch ≤ H) :
    ∃ booked : ValidatorIndex → ℕ,
      PinPostBooked config checks run ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset
        booked ∧
      stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset ≤
        M + (H - c) * consolidationCapAt config preset T + consolidationCarryExcess
          (consolidationCapAt config preset T) split ∧
      pinConsolidationInflow 1 call fin ≤
        stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset +
          ∑ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
            (pinInflowMass fin v.toNat - booked v) :=
  Run.pinChargedSpend_carryExcess_le pq call run empty delay invariant
    (consolidationCapAt config preset T)
    (fun step contained _ computed =>
      consolidationChurnLimit_le_capAt order (totals step contained) computed)
    c H M
    (fun v member charge charged index => by
      obtain ⟨after, within⟩ := window v member charge charged index
      -- The charge's amount is an effective balance at its step's input.
      obtain ⟨_, _, step, contained, i, old, found, amount⟩ :=
        Run.departureCharge_amount_at run charged
      exact ⟨after, within, amount ▸ effective step contained i old found⟩)

end EthLib.Consensus.Models.Network
