import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Transition.Operations
import EthLib.Consensus.Transition.Withdrawals

/-!
# From PQ a padded compounding credential drops the effective balance with no loss of balance

Control for lane D's PQ first-drop form, open finding (a) (#14/7582047026).

Before PQ the cap of a compounding validator ignores bytes 1 and 2 of its credentials.

From PQ `withdrawalMaxEffectiveBalance` reads them as a stored cap in ETH.

Nothing checks those bytes when a deposit creates the validator, and the upgrade keeps them.

`cred` is compounding with bytes 1 and 2 storing 100 ETH, on the mainnet preset.

The facts below are the functions that a run calls in order, not a whole state from genesis:

- `deposit_pre_pq`: a deposit of 2048 ETH at Fulu gets an effective balance of 2048 ETH.
- `cap_pre_pq`: at Heze its cap is still 2048 ETH.
- `upgrade_keeps`: the upgrade to PQ keeps a registered validator unchanged.
- `cap_pq`: from PQ its cap is 100 ETH.
- `clamp_rising`: a PQ epoch update with the balance risen to 2050 ETH sets 100 ETH.
  The effective balance falls by 1948 ETH while the balance rises.
- `clamp_dip`: a balance just below the band, 2047.7 ETH, sets 100 ETH too.
- `in_band`: a balance inside the band, 2048.1 ETH, keeps 2048 ETH.
- `deposit_pq`: the same deposit at PQ starts at 100 ETH, so no gap opens from PQ on.
- `swept_after_clamp`: once clamped, the sweep pays the balance above 100 ETH to the address.
- `not_swept_before_clamp`: before the clamp the sweep pays nothing.

So the balance above the cap is withdrawn to the validator's address, not burned.

The stake leaves the effective balance at the clamp, before the sweep pays the balance out.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.PaddedCapControl

open Base Uint64

/-- Compounding credentials whose bytes 1 and 2 store 100 ETH, with any address after them. -/
def cred : Bytes32 :=
  Vector.ofFn fun i : Fin 32 =>
    if i.val = 0 then 2 else if i.val = 1 then 100 else if i.val = 2 then 0 else 7

/-- A deposit of 2048 ETH with those credentials, applied at Fulu. -/
def deposited : Validator :=
  getValidatorFromDeposit Preset.mainnet .fusaka ⟨Vector.replicate 48 1⟩ cred 2048000000000

/-- The cap of the validator from PQ. -/
def capPq : Gwei := withdrawalMaxEffectiveBalance Preset.mainnet .pq deposited

theorem deposit_pre_pq : deposited.effectiveBalance = 2048000000000 := by decide

theorem cap_pre_pq :
    withdrawalMaxEffectiveBalance Preset.mainnet .hegota deposited = 2048000000000 := by
  decide

theorem upgrade_keeps (epoch delay : Epoch) :
    upgradePqValidator epoch delay true deposited = .ok deposited := rfl

theorem cap_pq : capPq = 100000000000 := by decide

theorem clamp_rising :
    updatedEffectiveBalance Preset.mainnet capPq 2050000000000 deposited.effectiveBalance =
      .ok 100000000000 := by
  rfl

theorem clamp_dip :
    updatedEffectiveBalance Preset.mainnet capPq 2047700000000 deposited.effectiveBalance =
      .ok 100000000000 := by
  rfl

theorem in_band :
    updatedEffectiveBalance Preset.mainnet capPq 2048100000000 deposited.effectiveBalance =
      .ok 2048000000000 := by
  rfl

theorem deposit_pq :
    (getValidatorFromDeposit Preset.mainnet .pq ⟨Vector.replicate 48 1⟩ cred
      2048000000000).effectiveBalance = 100000000000 := by
  decide

theorem swept_after_clamp :
    isPartiallyWithdrawableValidator Preset.mainnet .pq
      { deposited with effectiveBalance := 100000000000 } 2050000000000 = true := by
  decide

theorem not_swept_before_clamp :
    isPartiallyWithdrawableValidator Preset.mainnet .pq deposited 2050000000000 = false := by
  decide

end EthLib.Consensus.PaddedCapControl
