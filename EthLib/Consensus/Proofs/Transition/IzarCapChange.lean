module

public import EthLib.Consensus.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance

/-!
# Balance changes when the owner sets a sweep threshold

Izar `process_set_sweep_threshold_request` (1880af939, beacon-chain.md:4348–4376) writes
the validator, leaving its balance in place. A later effective balance update can therefore
use surplus that was already present when the validator was at its old cap.
-/

@[expose] public section

namespace EthLib.Consensus.IzarCapChange

open Base ConsolidationRounding

variable {preset : Preset} {fork : Fork} {s t : BeaconState preset fork}

/-- Neither accepting nor ignoring a threshold request changes any balance. -/
theorem balances_of_request {izar : .izar ≤ fork} {request : SetSweepThresholdRequest}
    (ok : processSetSweepThresholdRequest s izar request = .ok t) :
    t.balances = s.balances := by
  unfold processSetSweepThresholdRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' first | split at ok | contradiction | (cases ok; rfl)
  rw [liftAccessor, mapError_ok_iff] at ok
  obtain ⟨_, rfl⟩ := setValidator_ok ok
  rfl

/-- A sequence of requests can raise and lower caps without booking a single credit. -/
theorem balances_of_requests {izar : .izar ≤ fork} {requests : List SetSweepThresholdRequest}
    (ok : requests.foldlM (fun state r => processSetSweepThresholdRequest state izar r) s = .ok t) :
    t.balances = s.balances := by
  induction requests generalizing s with
  | nil => cases ok; rfl
  | cons r rs ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, first, rest⟩ := ok
    exact (ih rest).trans (balances_of_request first)

/-- Charge the opening surplus even at the old cap. The ledger books only later credits.

`level` is the balance identity of `StakeFall.run_level` up to the update. The endpoint
may use any cap. No cap order or change count enters the bound. -/
theorem rise_of_ledger {i : Nat} {v : Validator} {opening effective credits debits up : Nat}
    (found : s.validators.data[i]? = some v)
    (level : ∀ b, s.balances.data[i]? = some b → opening + credits = b.toNat + debits)
    (update : processEffectiveBalanceUpdates s = .ok t) :
    ∃ w, t.validators.data[i]? = some w ∧
      w.effectiveBalance.toNat ≤ effective + credits + up +
        (opening - (effective + up)) +
        (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
          preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat := by
  obtain ⟨b, r, down, _, read, after, downEq, _, value⟩ :=
    (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok update).2 i v found
  refine ⟨_, after, ?_⟩
  have := level b read
  change r.toNat ≤ _
  rw [value, ← downEq]
  unfold updated
  have := rounded_le preset.EFFECTIVE_BALANCE_INCREMENT.toNat b.toNat
  split <;> omega

/-- A batch of threshold changes followed by the epoch update can use the opening balance,
but it cannot raise the effective balance above both the old effective balance and that balance.
The validator index must still exist when the update reads it. -/
theorem rise_of_requests {izar : .izar ≤ fork} {requests : List SetSweepThresholdRequest}
    {m : BeaconState preset fork} {i : Nat} {b : Gwei} {v : Validator}
    (read : s.balances.data[i]? = some b)
    (batch : requests.foldlM (fun state r => processSetSweepThresholdRequest state izar r) s = .ok m)
    (found : m.validators.data[i]? = some v)
    (update : processEffectiveBalanceUpdates m = .ok t) :
    t.balances = s.balances ∧ ∃ w, t.validators.data[i]? = some w ∧
      w.effectiveBalance.toNat ≤ max v.effectiveBalance.toNat b.toNat := by
  obtain ⟨same, each⟩ := IzarEffectiveBalance.processEffectiveBalanceUpdates_ok update
  have kept := balances_of_requests batch
  obtain ⟨bal, r, _, _, before, after, _, _, value⟩ := each i v found
  rw [kept, read, Option.some.injEq] at before
  subst bal
  refine ⟨same.trans kept, _, after, ?_⟩
  change r.toNat ≤ _
  rw [value]
  unfold updated
  have := rounded_le preset.EFFECTIVE_BALANCE_INCREMENT.toNat b.toNat
  split <;> omega

end EthLib.Consensus.IzarCapChange
