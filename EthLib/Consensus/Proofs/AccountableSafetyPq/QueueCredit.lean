module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInheritedCarries

/-!
# The credit for the epochs that the departure queues already hold

A booking at or after `x` lands no earlier than its queue's opening epoch, `openExitEpoch x`.

So the net reading, `directChargesPqNet`, counts each departure churn from that epoch.

The credit against `directChargesPq` is `lookahead + q` epochs of each churn, four times.

Here `q` is how far the queue's stored epoch lies past the first landing epoch.

This is pq-orbit-swarm task 483.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models.Network

variable {preset : Preset} {config : Config}

/-- **The direct charges are the net charges plus four times each queue's held epochs.**

A queue holds the epochs from `x`'s next epoch to its opening, `open - epoch(x) - 1`.

Each opening must be at most `high + 2`, so that the window reaches it. -/
theorem directChargesPq_eq_net_add_credit (x : ForkedBeaconState preset) (high : Nat)
    (exitLate : openExitEpoch x ≤ high + 2)
    (consolidationLate : openConsolidationEpoch x ≤ high + 2) :
    directChargesPq config preset (windowEpochs x high) =
      directChargesPqNet config x high +
        4 * ((openExitEpoch x - ((getCurrentEpoch x.state).toNat + 1)) *
          pinExitChurn config preset) +
        4 * ((openConsolidationEpoch x - ((getCurrentEpoch x.state).toNat + 1)) *
          pinConsolidationChurn config preset) := by
  set W := windowEpochs x high
  set nE := high + 2 - openExitEpoch x
  set nC := high + 2 - openConsolidationEpoch x
  set aE := openExitEpoch x - ((getCurrentEpoch x.state).toNat + 1)
  set aC := openConsolidationEpoch x - ((getCurrentEpoch x.state).toNat + 1)
  -- Each queue opens after `x`'s epoch, so the window splits at its opening.
  have splitE : W = nE + aE := by
    simp only [W, nE, aE, windowEpochs]
    unfold openExitEpoch at exitLate ⊢
    split at exitLate <;> simp_all <;> omega
  have splitC : W = nC + aC := by
    simp only [W, nC, aC, windowEpochs]
    unfold openConsolidationEpoch at consolidationLate ⊢
    split at consolidationLate <;> simp_all <;> omega
  have rates : W * (6 * pinExitChurn config preset + 4 * pinConsolidationChurn config preset) =
      W * (2 * pinExitChurn config preset) + (nE + aE) * (4 * pinExitChurn config preset) +
        (nC + aC) * (4 * pinConsolidationChurn config preset) := by
    rw [← splitE, ← splitC]
    ring
  unfold directChargesPq directChargesPqNet
  rw [rates]
  ring

/-- **A queue held for `q` epochs at the PQ churn: the credit covers its queued exits on mainnet.**

At `q = 10`, the stored exit epoch is ten epochs past the first landing epoch.

The queued core exits are at most ten epochs of the PQ exit churn, 5,120 ETH.

The direct reading charges them four times, 20,480 ETH, and the credit is 4 · 14 · 512 ETH.

So the net reading with the queued exits is 8,192 ETH below the direct charges without them. -/
theorem queueCredit_mainnet (x : ForkedBeaconState Preset.mainnet) (high : Nat)
    (stored : openExitEpoch x = (getCurrentEpoch x.state).toNat + 1 + 4 + 10)
    (exitLate : openExitEpoch x ≤ high + 2)
    (consolidationLate : openConsolidationEpoch x ≤ high + 2)
    (queued : windowQueuedCoreExitStake x high ≤
      10 * pinExitChurn Config.mainnet Preset.mainnet) :
    4 * windowQueuedCoreExitStake x high + directChargesPqNet Config.mainnet x high +
        8192 * 10 ^ 9 ≤
      directChargesPq Config.mainnet Preset.mainnet (windowEpochs x high) := by
  rw [directChargesPq_eq_net_add_credit x high exitLate consolidationLate, stored]
  rw [pinExitChurn_mainnet] at queued ⊢
  have held : (getCurrentEpoch x.state).toNat + 1 + 4 + 10 -
      ((getCurrentEpoch x.state).toNat + 1) = 14 := by omega
  rw [held]
  omega

/-- **A queue overfilled before the upgrade: the credit counts only PQ churn epochs.**

Take the same ten held epochs, filled at twice the PQ exit churn before the upgrade.

The queued core exits are then at most 10,240 ETH, charged four times: 40,960 ETH.

The credit is still 4 · 14 · 512 ETH, so 12,288 ETH of the queued charge stays uncovered.

What the open epoch carries above the PQ churn stays in `pinCarryExcess`, read as before. -/
theorem queueOverfill_mainnet (x : ForkedBeaconState Preset.mainnet) (high : Nat)
    (stored : openExitEpoch x = (getCurrentEpoch x.state).toNat + 1 + 4 + 10)
    (exitLate : openExitEpoch x ≤ high + 2)
    (consolidationLate : openConsolidationEpoch x ≤ high + 2)
    (queued : windowQueuedCoreExitStake x high ≤
      10 * (2 * pinExitChurn Config.mainnet Preset.mainnet)) :
    4 * windowQueuedCoreExitStake x high + directChargesPqNet Config.mainnet x high ≤
      directChargesPq Config.mainnet Preset.mainnet (windowEpochs x high) + 12288 * 10 ^ 9 := by
  rw [directChargesPq_eq_net_add_credit x high exitLate consolidationLate, stored]
  rw [pinExitChurn_mainnet] at queued ⊢
  have held : (getCurrentEpoch x.state).toNat + 1 + 4 + 10 -
      ((getCurrentEpoch x.state).toNat + 1) = 14 := by omega
  rw [held]
  omega

end EthLib.Consensus.DirectSafety
