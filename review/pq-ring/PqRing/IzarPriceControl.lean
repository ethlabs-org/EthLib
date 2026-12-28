import EthLib.Consensus.Participation
import Mathlib.Data.Nat.Sqrt

namespace EthLib.Consensus

/-- The proposer credit bound's two-epoch attestation price in Gwei at the Izar cap.

The four lists use a 34 million ETH active stake floor and an orbit multiplier bound of 1,036.
This checks the arithmetic, not that a run meets those bounds. -/
theorem price_492_izar :
    let p := Preset.mainnet
    let c := Config.mainnet
    let w := p.MAX_EFFECTIVE_BALANCE_IZAR.toNat / p.EFFECTIVE_BALANCE_INCREMENT.toNat *
      (p.EFFECTIVE_BALANCE_INCREMENT.toNat * p.BASE_REWARD_FACTOR.toNat /
        Nat.sqrt (34000000 * 10 ^ 9))
    let flags := (PARTICIPATION_FLAG_WEIGHTS_PQ.map UInt64.toNat).sum
    4 * (c.CORE_SIZE.toNat * w + c.ORBIT_SIZE.toNat * (1036 * w)) * flags / 448 =
      1518006697984 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  rw [root]
  decide +kernel

#print axioms price_492_izar

end EthLib.Consensus
