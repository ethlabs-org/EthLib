import PqRing.DrawSyncControl
import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalance

/-!
# A mid-epoch state whose balance lies above its effective balance and the upward band

The core balance law (pq-orbit-swarm task 381) charges a rising key its `openingSurplusAt` at `x`.

Effective balances move only at an epoch's boundary.

So a block credit earlier in the epoch can leave a balance above the band at a mid-epoch `x`.

That surplus becomes rise at the next boundary, and no event after `x` credits it.

Its state is on the mainnet preset at PQ, at slot 3 of epoch 0.

Its registry is one compounding validator with effective balance 32 ETH and balance 40 ETH.

- `bands_fail`: the balance exceeds the effective balance and the upward band, 1.25 ETH.
- `surplus_eq`: `openingSurplusAt` there is the excess, 40 − 32 − 1.25 = 6.75 ETH.
-/

namespace EthLib.Consensus.OpeningSurplusControl

open Base DrawSyncControl DirectSafety

/-- A compounding validator with effective balance 32 ETH, below its 2,048 ETH cap. -/
def lowV : Validator := activeAt 32000000000

/-- A mainnet PQ state at slot 3, whose registry is `lowV` with balance 40 ETH. -/
noncomputable def state : BeaconState Preset.mainnet .pq :=
  { anyState Preset.mainnet .pq (by decide) with
    slot := 3
    validators := .ofData #[lowV] fun before => absurd before (by decide)
    balances := ⟨#[40000000000], fun before => absurd before (by decide)⟩ }

/-- The registry read at position 0. -/
theorem read_validator : state.validators.data[0]? = some lowV := rfl

/-- The balance read at position 0. -/
theorem read_balance : state.balances.data[0]? = some 40000000000 := rfl

/-- The state is inside epoch 0, past its first slot. -/
theorem mid_epoch : getCurrentEpoch state = 0 ∧ state.slot = 3 :=
  ⟨by simp [getCurrentEpoch, computeEpochAtSlot, state]; decide, rfl⟩

/-- Its balance exceeds its effective balance and the upward band. -/
theorem bands_fail :
    effectiveAt (⟨.pq, state⟩ : ForkedBeaconState Preset.mainnet) 0 + Preset.mainnet.upwardBand <
      actualBalanceAt (⟨.pq, state⟩ : ForkedBeaconState Preset.mainnet) 0 := by
  simp only [effectiveAt, actualBalanceAt, read_validator, read_balance]
  decide

/-- `openingSurplusAt` is the excess, 6.75 ETH. -/
theorem surplus_eq :
    openingSurplusAt (⟨.pq, state⟩ : ForkedBeaconState Preset.mainnet) 0 = 6750000000 := by
  simp only [openingSurplusAt, effectiveAt, actualBalanceAt, StakeFall.capAt, read_validator,
    read_balance]
  decide

end EthLib.Consensus.OpeningSurplusControl
