import EthLib.Consensus.Credentials
import EthLib.Consensus.Preset

/-!
# A cap can fall across the upgrade to PQ

This is a control for pq-orbit-swarm task 405, on `StakeFall.capAt_mono`.

`capAt_mono` takes a run that starts at PQ, with every threshold floored.

Before PQ a compounding validator's cap is `MAX_EFFECTIVE_BALANCE_ELECTRA`, 2,048 ETH.

From PQ it is the stored `sweep_threshold`.

At a38bf7c07 a self-registration records its own threshold, from 32 ETH up.

The registration pass raises it to the effective balance, `max(threshold, effective_balance)`.

So a compounding validator with 60 ETH that registers 100 ETH holds the threshold 100 ETH.

- `cap_before`: `withdrawalMaxEffectiveBalance` of `preV` at Heze is 2,048 ETH.
- `cap_after`: that of `postV`, `preV` with threshold 100 ETH, at PQ is 100 ETH.
- `cap_falls`: the second is below the first.

These check the cap expressions only, on two validator records.

They do not run an upgrade step: `postV` is written by hand as what the pass gives `preV`.

They witness no crossing on a run from genesis.

PQ-FORK gives a fall in effective balance across the upgrade, 1,000 ETH to 500 ETH.

That case is an illustration only.
-/

namespace EthLib.Consensus.CapFallControl

open Base

/-- A compounding validator with 60 ETH before PQ, which ignores its threshold field. -/
def preV : Validator where
  pubkey := default
  withdrawalCredentials := Vector.replicate 32 0 |>.set 0 0x02
  effectiveBalance := 60000000000
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := 0
  exitEpoch := FAR_FUTURE_EPOCH
  withdrawableEpoch := FAR_FUTURE_EPOCH
  xmssPubkey := Validator.zeroKey
  vrfRoot := Validator.zeroKey
  sweepThreshold := 0

/-- `preV` with the threshold that the pass gives a registration of 100 ETH, above its 60 ETH. -/
def postV : Validator := { preV with sweepThreshold := 100000000000 }

theorem cap_before :
    withdrawalMaxEffectiveBalance Preset.mainnet .hegota preV = 2048000000000 := by
  decide

theorem cap_after : withdrawalMaxEffectiveBalance Preset.mainnet .pq postV = 100000000000 := by
  decide

theorem cap_falls :
    withdrawalMaxEffectiveBalance Preset.mainnet .pq postV <
      withdrawalMaxEffectiveBalance Preset.mainnet .hegota preV := by
  decide

#print axioms cap_falls

end EthLib.Consensus.CapFallControl
