import PqRing.EnterCoreControl
import EthLib.Consensus.BeaconApi.Rewards

namespace EthLib.Consensus.Ring.ApiOrbitControl

open BeaconApi

private def state (c : UInt64) : BeaconState Preset.minimal .pq := { EnterCoreControl.s0 with
  slot := 15
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  attestingSets := fun _ => Vector.ofFn fun i =>
    ⟨i.val.toUInt64, ⟨#[], by decide⟩, ⟨#[0], by decide⟩, c⟩ }

/-- The state stores an oversized candidate count; it is not a run from genesis.
The target penalty is 568204 Gwei before scaling. Its checked product fits UInt64,
but its negative does not fit the signed response field. -/
theorem singleton_orbit_range_error :
    ((attestationRewards Config.minimal (state (2 ^ 44)) []).toOption.map (·.map (·.target))) =
      some [-(568204 * 2 ^ 44), 0, 0] ∧
    attestationRewardsResponse Config.minimal (state (2 ^ 44)) 0 [] = .error rewardOutOfRange := by
  cbv
  exact ⟨rfl, trivial⟩

end EthLib.Consensus.Ring.ApiOrbitControl
