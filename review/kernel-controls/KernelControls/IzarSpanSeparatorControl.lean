import PqRing.EnterCoreControl
import EthLib.Consensus.Churn
import EthLib.Consensus.Time
import EthLib.Consensus.Transition.UpgradePq

/-!
# Control: the Izar cap misses a source booked during Izar

Control for pq-orbit-swarm task 407: a step-level separator, with distinct fork epochs.

It checks the counterexample of PQ-FORK's task 407 entry on the functions the steps call.

It is not a run, and no state here is reached from genesis.
-/

-- The schedule: Izar at epoch 1,000 and PQ at epoch 1,010, with the mainnet delays.
--
-- Under Heze the consolidation queue reached epoch F + 2^14 + 1 = 17,395, with no churn left.
-- The Izar rewrite carries that queue epoch (`upgradeToIzar_earliestConsolidation`).
-- At epoch F − 1 = 1,009 a source of 2,048 ETH is booked at a churn of 675 ETH per epoch.
-- The upgrade to PQ copies the validators (`upgradeNext_pq_validators_eq`), so its exit stays.

namespace EthLib.Consensus.IzarSpanSeparatorControl

open Base Uint64

/-- The Izar fork epoch F_I. -/
def izarEpoch : Epoch := 1000

/-- The PQ fork epoch F, after F_I. -/
def pqEpoch : Epoch := 1010

/-- The queue epoch that the Heze backlog left, F + 2^14 + 1. -/
def queueEpoch : Epoch := 17395

/-- The consolidation churn of one epoch, 675 ETH, the measured mainnet figure. -/
def churn : Gwei := 675000000000

/-- A source of 2,048 ETH. -/
def amount : Gwei := 2048000000000

/-- A booking at epoch F − 1 opens `MAX_SEED_LOOKAHEAD + 1` epochs later. -/
theorem first : (computeActivationExitEpoch Preset.mainnet (pqEpoch - 1)).toOption = some 1014 := by
  decide +kernel

/-- The queue places the source after the backlog, at 17,399: past F + 2^14. -/
theorem booked :
    (churnQueue queueEpoch 1014 churn 0 amount).toOption.map Prod.fst = some 17399 := by
  decide +kernel

/-- A source with exit 17,399 that waits the usual 256 epochs. -/
def source : Validator :=
  { Ring.EnterCoreControl.validatorWith 1 amount with
    exitEpoch := 17399, withdrawableEpoch := 17399 + 256 }

/-- Had it been queued before the rewrite, the cap would bound it by F_I + 2^14 = 17,384. -/
theorem capped_if_before :
    (upgradePqValidator izarEpoch Config.mainnet.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
      false source).toOption.map (fun v => (v.exitEpoch, v.withdrawableEpoch)) =
      some (1000, 17384) := by
  decide +kernel

/-- Booked after the rewrite, it keeps its exit, which is not F_I, so `drained` holds for it. -/
theorem drained_holds : source.exitEpoch ≠ izarEpoch := by decide

/-- It withdraws after the cap date: with `fin` one epoch earlier, it is still charged there.

`fin` is at 17,654, past F_I + 2^14 = 17,384 and past F + 4 + 256 = 1,270, the `late` bound.
Its exit is assigned at the split, so it is outside `post`, whatever `fin` past the cap. -/
theorem charged_past_cap :
    izarEpoch.toNat + Config.mainnet.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ 17654 ∧
      pqEpoch.toNat + 4 + Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ 17654 ∧
      17654 < source.withdrawableEpoch.toNat ∧ source.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  decide +kernel

end EthLib.Consensus.IzarSpanSeparatorControl
