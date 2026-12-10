import PqRing.EntryCredit
import PqRing.EnterCoreControl

namespace EthLib.Consensus.Ring.EntryCredit

open Base Uint64

private def config : Config := { Config.minimal with CORE_SIZE := 3, CONSOLIDATION_CHURN_LIMIT_QUOTIENT := 1 }

private def cap : Gwei := Preset.minimal.MAX_EFFECTIVE_BALANCE_PQ

private def state : BeaconState Preset.minimal .pq := { EnterCoreControl.s0 with
  validators := .ofData #[EnterCoreControl.validatorWith 0 cap, EnterCoreControl.validatorWith 1 cap,
    EnterCoreControl.validatorWith 2 cap, EnterCoreControl.validatorWith 3 257000000000,
    EnterCoreControl.validatorWith 4 514000000000, EnterCoreControl.validatorWith 5 0] (by decide)
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  attestingSets := fun _ => Vector.replicate _ ⟨10, ⟨#[0, 1, 5], by decide⟩, ⟨#[], by decide⟩, 0⟩ }

/-- Two core updates on constructed inputs, not a run from genesis. The intervening state
retains the first update's credit and core, advances finality, and places a 514 ETH validator
in the orbit. A quotient of one makes the fresh entry churn 257 ETH. -/
private def separator : Except AccessorError (Gwei × List ValidatorIndex × Nat × Nat × Nat × Gwei) := do
  -- Validator 5 keeps the leak on the banking branch (ring spec fb9dcbd93).
  let (banked, kept) ← Consensus.updateCore config state (by decide) 11 [2, 3, 4, 5]
  let set : Consensus.AttestingSet Preset.minimal := ⟨11, ← toAttestingSetIndices kept,
    ⟨#[4], by decide⟩, 1⟩
  let recovered := { banked with
    slot := 88
    finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
    attestingSets := fun _ => Vector.replicate _ set }
  let churn ← Consensus.getCoreEntryChurnLimit config recovered
  let (out, core) ← Consensus.updateCore config recovered (by decide) 12 [2, 3, 5]
  -- Only the two new members spend the recovery budget.
  let balances ← (core.filter (!kept.contains ·)).mapM (effectiveBalanceAt recovered)
  return (banked.coreEntryBalance (by decide), core, (balances.map UInt64.toNat).sum, churn.toNat, kept.length,
    out.coreEntryBalance (by decide))

set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 2000000 in
/-- The leak banks exactly MAX from two MAX-sized departures. The healthy update spends
MAX plus its own churn with zero departures and no remainder, attaining the window bound. -/
theorem capped_equality :
    separator.toOption = some (8192000000000, [2, 3, 5], 8449000000000, 257000000000, 1, 0) ∧
      cap.toNat + 257000000000 = 8449000000000 := by
  cbv
  exact ⟨rfl, trivial⟩

end EthLib.Consensus.Ring.EntryCredit
