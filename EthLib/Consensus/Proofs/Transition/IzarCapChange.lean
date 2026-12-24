module

public import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance

/-!
# Proofs: the rise of an effective balance over a ledger

A balance can hold a surplus above the effective balance when a ledger starts.

A later effective balance update can use that surplus as well as the credits that the ledger books.
-/

@[expose] public section

namespace EthLib.Consensus.IzarCapChange

open Base ConsolidationRounding

variable {preset : Preset} {fork : Fork} {s t : BeaconState preset fork}

/-- Charge the opening surplus even at the old cap. The ledger books only later credits.

`level` is the balance identity of `StakeFall.run_level` up to the update.

The endpoint may use any cap.

No cap order or change count enters the bound. -/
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

end EthLib.Consensus.IzarCapChange
