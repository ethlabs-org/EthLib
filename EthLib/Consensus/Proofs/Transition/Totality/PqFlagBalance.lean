module

public import EthLib.Consensus.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Participation
public import EthLib.Consensus.Proofs.Transition.FfgStake
import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace EthLib.Consensus

open Base Models

/-- PQ `get_flag_index_deltas` (6a1619b43) divides by the stake of the previous attesting set.

Every signer is in that set, and both totals apply the same one-increment floor. -/
theorem participating_le_flagRewardBalance {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {altair : .altair ≤ fork} {flag : UInt64} {indices : List ValidatorIndex} {p d : Gwei}
    (listed : getUnslashedParticipatingIndices state altair flag (getPreviousEpoch state) = .ok indices)
    (weighed : getTotalBalance state indices = .ok p) (denom : flagRewardBalance state = .ok d) :
    p ≤ d := by
  simp only [flagRewardBalance, ite_eq_left pq, bind_ok_iff] at denom
  obtain ⟨all, read, whole⟩ := denom
  obtain rfl := getActiveValidatorIndicesChecked_ok read
  rw [UInt64.le_iff_toNat_le, (getTotalBalance_ok_iff_stake.mp weighed).2.2,
    (getTotalBalance_ok_iff_stake.mp whole).2.2]
  apply max_le_max_left
  exact stake_mono fun i hi => List.mem_toFinset.mpr
    (mem_getUnslashedParticipatingIndices listed i (List.mem_toFinset.mp hi)).1

/-- The cached PQ epoch-end scenario puts a 13 ETH floor on the base reward total (r1022d).

At the 2^57 Gwei registry budget the 27-weight target has the largest pre-division product. -/
theorem flagNumerator_le_pqEpochEnd_mainnet {total increments weight participants : Nat}
    (floor : 13 * 10 ^ 9 ≤ total) (cap : increments ≤ 8192) (priced : weight ≤ 27)
    (budgeted : participants ≤ 2 ^ 57 / 10 ^ 9) :
    increments * (64000000000 / total.sqrt) * weight * participants ≤ 17892589705217998848 := by
  have root : Nat.sqrt (13 * 10 ^ 9) = 114017 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have rootLe := Nat.sqrt_le_sqrt floor
  rw [root] at rootLe
  have per := Nat.div_le_div_left (a := 64000000000) rootLe (by decide : 0 < 114017)
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul cap per) priced) budgeted).trans (by decide)

end EthLib.Consensus
