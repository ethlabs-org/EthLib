import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# From PQ, one queued partial can pay more than the Electra band

Arbitrary-state control for `effectiveFall_le`'s `maskCap` (r633), on the mainnet preset.

It is not a run from genesis; it checks the cap reads that the bound rests on.

- `stored2048`: a compounding validator storing 2048 ETH, at effective balance 2048 ETH.
- `reswitched`: a switch request from PQ stores `MAX_EFFECTIVE_BALANCE_PQ` in bytes 1 and 2.
- `reswitched_cap`: its cap from PQ is then 8192 ETH, the largest cap of PQ (`capMaxAt`).
- `grown_capped`: at effective balance 8192 ETH it is within its cap and its cap law.
- `owed_exceeds`: one queued partial of 8160 ETH exceeds the Electra band.
  The partial is capped at the effective balance above `MIN_ACTIVATION_BALANCE`.
  The band is `MAX_EFFECTIVE_BALANCE_ELECTRA - MIN_ACTIVATION_BALANCE`.
- `old_maskCap` and `new_maskCap`: the sweep bound is 16128 ETH before PQ and 65280 ETH from PQ.
-/

namespace EthLib.Consensus.MaskCapControl

open Base

/-- Compounding credentials whose bytes 1 and 2 store `low + 256 * high` increments. -/
def storing (low high : UInt8) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 1 then low else if i.val = 2 then high else 2

/-- A compounding validator storing 2048 ETH, at effective balance 2048 ETH. -/
def stored2048 : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, storing 0 8, 2048000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The same validator after a switch request from PQ, which stores the PQ maximum. -/
def reswitched : Validator :=
  setMaxEffectiveBalance Preset.mainnet stored2048 Preset.mainnet.MAX_EFFECTIVE_BALANCE_PQ

/-- Before the switch its cap from PQ is 2048 ETH. -/
theorem stored2048_cap :
    withdrawalMaxEffectiveBalance Preset.mainnet .pq stored2048 = 2048000000000 := by
  decide

/-- After the switch its cap from PQ is 8192 ETH, the largest cap of PQ. -/
theorem reswitched_cap :
    withdrawalMaxEffectiveBalance Preset.mainnet .pq reswitched = 8192000000000 ∧
      capMaxAt Preset.mainnet .pq = 8192000000000 := by
  decide

/-- At effective balance 8192 ETH it is within its cap and within its cap law. -/
theorem grown_capped :
    let grown := { reswitched with effectiveBalance := 8192000000000 }
    grown.effectiveBalance ≤ withdrawalMaxEffectiveBalance Preset.mainnet .pq grown ∧
      grown.effectiveBalance ≤ capBoundAt Preset.mainnet .pq grown := by
  decide

/-- A queued partial of 8160 ETH exceeds the Electra band of one owed validator.

The partial is capped at the effective balance above the activation balance. -/
theorem owed_exceeds :
    min 8160000000000 (8192000000000 - Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat) >
      Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat -
        Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat := by
  decide

/-- The sweep bound before PQ: 8 partials of 2016 ETH. -/
theorem old_maskCap :
    Preset.mainnet.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
      (Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat -
        Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat) = 16128000000000 := by
  decide

/-- The sweep bound from PQ: 8 partials of 8160 ETH. -/
theorem new_maskCap :
    Preset.mainnet.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
      ((capMaxAt Preset.mainnet .pq).toNat - Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat) =
      65280000000000 := by
  decide

/-- Before PQ the new bound is the old one: `capMaxAt` is the Electra cap. -/
theorem capMaxAt_hegota : capMaxAt Preset.mainnet .hegota =
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  decide

end EthLib.Consensus.MaskCapControl
