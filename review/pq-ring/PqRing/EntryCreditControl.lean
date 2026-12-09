import PqRing.EntryCredit
import PqRing.EnterCoreControl

namespace EthLib.Consensus.Ring.EntryCredit

open Base Uint64

private def config : Config := { Config.minimal with CORE_SIZE := 2, CONSOLIDATION_CHURN_LIMIT_QUOTIENT := 1 }

private def cap : Gwei := Preset.minimal.MAX_EFFECTIVE_BALANCE_PQ

private def state : BeaconState Preset.minimal .pq := { EnterCoreControl.s0 with
  validators := .ofData #[EnterCoreControl.validatorWith 0 cap, EnterCoreControl.validatorWith 1 cap,
    EnterCoreControl.validatorWith 2 cap, EnterCoreControl.validatorWith 3 cap,
    EnterCoreControl.validatorWith 4 514000000000] (by decide)
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  attestingSets := fun _ => Vector.replicate _ ⟨10, ⟨#[0, 1], by decide⟩, ⟨#[], by decide⟩, 0⟩ }

/-- Two core updates on constructed inputs, not a run from genesis. The intervening state
retains the first update's credit and core, advances finality, and places a 514 ETH validator
in the orbit. A quotient of one makes the fresh entry churn 257 ETH. -/
private def separator : Except AccessorError (Gwei × List ValidatorIndex × Nat × Nat × Nat × Gwei) := do
  let (banked, kept) ← Consensus.updateCore config state (by decide) 11 [2, 3, 4]
  let set : Consensus.AttestingSet Preset.minimal := ⟨11, ← toAttestingSetIndices kept,
    ⟨#[4], by decide⟩, 1⟩
  let recovered := { banked with
    slot := 88
    finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
    attestingSets := fun _ => Vector.replicate _ set }
  let f ← flows config recovered (by decide) 12 [2, 3, 4]
  let (out, core) ← Consensus.updateCore config recovered (by decide) 12 [2, 3, 4]
  return (banked.coreEntryBalance (by decide), core, f.entered, f.fresh, f.departed,
    out.coreEntryBalance (by decide))

/-- The healthy update spends 16,384 ETH from a preceding leak with no new departure.
Its admissions exceed MAX plus its own churn. -/
theorem uncapped_separator :
    separator.toOption = some (16384000000000, [2, 3], 16384000000000, 257000000000, 0, 0) ∧
      cap.toNat + 257000000000 < 16384000000000 := by
  cbv
  exact ⟨rfl, trivial⟩

end EthLib.Consensus.Ring.EntryCredit
