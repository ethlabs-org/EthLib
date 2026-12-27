module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.EffectiveKept

/-!
# A run that has left Phase 0 is past epoch 0

A genesis state is at Phase 0, and an upgrade is due only on entry to an epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A state that a run from genesis reaches at Altair or later is past epoch 0. -/
theorem Run.epoch_pos_of_altair {g last : ForkedBeaconState preset}
    (run : Run config checks g last)
    -- The run starts from a genesis state, which is at Phase 0.
    (genesis : Genesis config checks g)
    -- The last state is at Altair or later.
    (altair : .altair ≤ last.fork) :
    -- The epoch of the last state is positive.
    0 < (getCurrentEpoch last.state).toNat := by
  induction run with
  | nil =>
    rw [genesis.phase0] at altair
    exact absurd altair (by decide)
  | @snoc middle last pre step ih =>
    have mono := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    by_cases earlier : .altair ≤ middle.fork
    · exact Nat.lt_of_lt_of_le (ih earlier) mono
    · cases step with
      | block => exact absurd altair earlier
      | slot ok =>
        -- A slot step within epoch 0 keeps the fork.
        refine Nat.pos_of_ne_zero fun zero => ?_
        have same : getCurrentEpoch last.state = getCurrentEpoch middle.state :=
          UInt64.toNat_inj.mp (by omega)
        obtain ⟨_, _, -, kept⟩ := advanceSlotAcross_of_same_epoch ok same
        exact earlier (congrArg ForkedBeaconState.fork kept ▸ altair)

end EthLib.Consensus
