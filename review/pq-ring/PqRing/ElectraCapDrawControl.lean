import EthLib.Consensus.Accessors

/-!
# From PQ the balance-weighted draws compare against the Electra cap

This is the control for the draw threshold of pq-orbit c49bb00df, for pq-orbit-swarm task 392.

Before c49bb00df, PQ `compute_balance_weighted_selection` compared against
`MAX_EFFECTIVE_BALANCE_PQ`, 8,192 ETH.

Since then it compares against `MAX_EFFECTIVE_BALANCE_ELECTRA`, 2,048 ETH, as Gloas does.

The draw at index 0 reads bytes 0 and 1 of the hash as `r`, little-endian.

It accepts a balance `b` when `M * r ≤ b * 65535`, where `M` is the threshold.

- `pq_accepts_4096`: at PQ, a balance of 4,096 ETH with `r = 40000` is accepted.
  With the old threshold, `8,192 * 40,000 > 4,096 * 65,535`, so the old rule refused it.
- `pq_accepts_cap_at_any_r`: at PQ, a balance of 2,048 ETH is accepted at `r = 65535`.
  With the old threshold it was accepted only for `r ≤ 16383`.
- `pq_equals_heze`: the PQ draw equals the Heze draw on these inputs.
- `old_threshold_refuses`: the arithmetic of the old rule on the same inputs.
-/

namespace EthLib.Consensus.ElectraCapDrawControl

open Base

/-- A hash whose first two bytes give `r`, little-endian. -/
def randomWith (r : Nat) : Bytes32 :=
  (Vector.replicate 32 (0 : UInt8)).set 0 (UInt8.ofNat (r % 256)) |>.set 1 (UInt8.ofNat (r / 256))

/-- At PQ, a balance of 4,096 ETH with `r = 40000` is accepted. -/
theorem pq_accepts_4096 :
    drawAccepts Preset.mainnet .pq (randomWith 40000) 0 4096000000000 = .ok true := by
  rfl

/-- At PQ, a balance of 2,048 ETH is accepted at the largest `r`. -/
theorem pq_accepts_cap_at_any_r :
    drawAccepts Preset.mainnet .pq (randomWith 65535) 0 2048000000000 = .ok true := by
  rfl

/-- At PQ the draw is the Heze draw on these inputs. -/
theorem pq_equals_heze :
    drawAccepts Preset.mainnet .pq (randomWith 40000) 0 4096000000000 =
        drawAccepts Preset.mainnet .hegota (randomWith 40000) 0 4096000000000 ∧
      drawAccepts Preset.mainnet .pq (randomWith 65535) 0 2048000000000 =
        drawAccepts Preset.mainnet .hegota (randomWith 65535) 0 2048000000000 :=
  ⟨rfl, rfl⟩

/-- The old threshold of 8,192 ETH refuses both inputs. -/
theorem old_threshold_refuses :
    ¬ (8192000000000 * 40000 ≤ 4096000000000 * 65535) ∧
      ¬ (8192000000000 * 65535 ≤ 2048000000000 * 65535) := by
  decide

end EthLib.Consensus.ElectraCapDrawControl
