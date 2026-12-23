import PqRing.OrbitRedrawDraws
import EthLib.Consensus.Proofs.ForkSchedule

/-!
# Control: a configuration with a schedule below the sentinel meets `upgraded`, mainnet does not

Kernel-checked control for `Config.ScheduledFrom`, pq-orbit-swarm task 436.

- `minimal_never_upgraded` and `mainnet_never_upgraded`: no epoch is past the disabled default.
  So the old premise `upgraded` fails under them.
  That no genesis run reaches PQ follows from the slot bound in `upgradeDue`, not from this check.
- `member_scheduled`: `member` is minimal with the forks at epochs 1 to 8 and PQ at epoch 10.
  It is in the family of `Config.minimal`.
- `member_keeps_minimal`: it keeps minimal's core, orbit, churn floor and slot duration.
- `anchor_upgraded`: the PQ state `OrbitRedrawControl.source`, at epoch 11, meets `upgraded`.
  It is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.ScheduledConfigControl

open Base Uint64

/-- No state's epoch is past minimal's Izar fork epoch, `FAR_FUTURE_EPOCH = 2^64 - 1`. -/
theorem minimal_never_upgraded {fork : Fork} (state : BeaconState Preset.minimal fork) :
    ¬ Config.minimal.IZAR_FORK_EPOCH < getCurrentEpoch state := by
  intro past
  have := UInt64.lt_iff_toNat_lt.mp past
  have := (getCurrentEpoch state).toNat_lt
  have far : Config.minimal.IZAR_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  omega

/-- No state's epoch is past mainnet's Izar fork epoch. -/
theorem mainnet_never_upgraded {fork : Fork} (state : BeaconState Preset.mainnet fork) :
    ¬ Config.mainnet.IZAR_FORK_EPOCH < getCurrentEpoch state := by
  intro past
  have := UInt64.lt_iff_toNat_lt.mp past
  have := (getCurrentEpoch state).toNat_lt
  have far : Config.mainnet.IZAR_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  omega

/-- Minimal with Altair to Heze at epochs 1 to 8 and PQ at epoch 10. -/
def member : Config := Config.minimal.withForkEpochs 1 2 3 4 5 6 7 8 10

/-- The member is in the family of `Config.minimal`: ordered, with PQ at a finite epoch. -/
theorem member_scheduled : member.ScheduledFrom Config.minimal :=
  ⟨by decide, by decide, 1, 2, 3, 4, 5, 6, 7, 8, 10, rfl⟩

/-- The member keeps the fields of minimal that are not fork epochs. -/
theorem member_keeps_minimal :
    member.CORE_SIZE = Config.minimal.CORE_SIZE ∧ member.ORBIT_SIZE = Config.minimal.ORBIT_SIZE ∧
      member.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA = Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA ∧
      member.SLOT_DURATION_MS = Config.minimal.SLOT_DURATION_MS :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The constructed PQ state at epoch 11 is past the member's Izar fork epoch. -/
theorem anchor_upgraded :
    member.IZAR_FORK_EPOCH < getCurrentEpoch OrbitRedrawControl.source := by
  decide +kernel

end EthLib.Consensus.ScheduledConfigControl
