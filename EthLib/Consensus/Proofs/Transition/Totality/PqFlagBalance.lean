module

public import EthLib.Consensus.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Participation
public import EthLib.Consensus.Proofs.Transition.FfgStake
import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace EthLib.Consensus

open Base Models

/-- At a cached PQ epoch end, each flag's previous signers can exceed current active stake by
`slack` Gwei (r1025a). This is a scenario assumption, not an exit-queue invariant. -/
def PreviousActiveWithin (config : Config) (state : BeaconState preset fork) (slack : Nat) : Prop :=
  ∀ (altair : .altair ≤ fork) (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) {indices p t},
    getUnslashedParticipatingIndices state altair flag.val.toUInt64 (getPreviousEpoch state) =
      .ok indices → getTotalBalance state indices = .ok p → getBaseRewardTotal config state = .ok t →
      p.toNat ≤ t.toNat + slack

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

/-- Bound the participating increments times the current rate before applying weights or scale.

`current` bounds the active increments at that rate by the square-root envelope.
Only the excess increments use the rate at the 13 ETH floor. -/
theorem previousBase_le_pqEpochEnd_mainnet {p t per : Nat}
    (previous : p ≤ t + 19456 * 10 ^ 9) (current : t / 10 ^ 9 * per ≤ 24296004096)
    (floorRate : per ≤ 561319) : p / 10 ^ 9 * per ≤ 35217026560 := by
  have inc : p / 10 ^ 9 ≤ t / 10 ^ 9 + 19456 := by omega
  have bounded := Nat.mul_le_mul_right per inc
  rw [Nat.add_mul] at bounded
  omega

/-- Budget the ordinary and scaled-orbit flag sum with the previous signers' excess included.

Each of the three flags satisfies the same bound on its base reward sum.
Rounding individual rewards down cannot increase the sum. -/
theorem scaledOrbitRoot_le_pqEpochEnd_mainnet {source target head scale : Nat}
    (hs : source ≤ 35217026560) (ht : target ≤ 35217026560) (hh : head ≤ 35217026560) :
    scale * ((source * 15 + target * 27 + head * 14) / 64) ≤ scale * 30814898240 := by
  exact Nat.mul_le_mul_left scale (by omega)

end EthLib.Consensus
