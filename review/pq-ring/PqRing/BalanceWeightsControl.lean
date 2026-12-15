import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalance

/-!
# The weights of the balance charges (pq-orbit-swarm task 381)

`balanceChargesAt` charges each key at the weight `coreBalanceDrift` gives it.

- `weighted`: on every tail, the falls count 2 and each recent voter at the end counts its rise 1.
  A boundary key, a recent voter outside the current core, counts its rise 3.
- `three_keys`: one key falls, one rises in the core and one rises at the boundary.
  They enter at exactly 2, 1 and 3.
- `bands_mainnet`: the window terms at 7,168 seats, 21,504 ETH in the budget, 43,008 in the rises.
-/

namespace EthLib.Consensus.BalanceWeightsControl

open Base Cryptography.Bls DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The charges of one key's rise, at its first position at `u`. -/
noncomputable def riseOf (x u : ForkedBeaconState preset) (events : List (BalanceEvent preset))
    (k : BLSPubkey) : Nat :=
  riseChargesAt x u {k} events

/-- On every tail, a recent voter in `u`'s core counts its rise once, a boundary key three times. -/
theorem weighted {x u : ForkedBeaconState preset} (tail : Run config checks x u) (high : Nat) :
    balanceChargesAt tail high = 2 * fallChargesAt x (tailEvents tail high) +
      ∑ k ∈ recentRefKeys u.state,
        (if k ∈ refKeys u.state then 1 else 3) * riseOf x u (tailEvents tail high) k := by
  classical
  unfold balanceChargesAt
  have one : ∀ S : Finset BLSPubkey, riseChargesAt x u S (tailEvents tail high) =
      ∑ k ∈ S, riseOf x u (tailEvents tail high) k := fun S => by
    simp only [riseChargesAt, riseOf, Finset.sum_singleton]
  rw [one, one, Finset.sdiff_eq_filter, Finset.sum_filter, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases member : k ∈ refKeys u.state
  · simp [member]
  · simp [member]
    ring

/-- A tail whose start holds one reference key `a`, and whose end has recent voters `b` and `c`.

`b` is in the end's core and `c` is a boundary key; they enter at exactly 2, 1 and 3. -/
theorem three_keys {x u : ForkedBeaconState preset} (tail : Run config checks x u) (high : Nat)
    {a b c : BLSPubkey} (distinct : b ≠ c) (start : refKeys x.state = {a})
    (recent : recentRefKeys u.state = {b, c}) (core : refKeys u.state = {b}) :
    balanceChargesAt tail high =
      2 * fallChargesAt x (tailEvents tail high) + 1 * riseOf x u (tailEvents tail high) b +
        3 * riseOf x u (tailEvents tail high) c ∧
    fallChargesAt x (tailEvents tail high) =
      StakeFall.penalties (keyPosition x.state a) (tailEvents tail high) +
        StakeFall.partials (keyPosition x.state a) (tailEvents tail high) := by
  refine ⟨?_, by simp [fallChargesAt, start]⟩
  rw [weighted, recent, core, Finset.sum_pair distinct]
  simp [distinct.symm, add_assoc]

/-- The window terms at mainnet's core size, in Gwei: 2 · 1.5 · 7,168 ETH in the budget.

The rises add 1.5 ETH per recent voter and 3 ETH per boundary key, at most 43,008 ETH. -/
theorem bands_mainnet :
    2 * StakeFall.windowTerm Preset.mainnet * Config.mainnet.CORE_SIZE.toNat = 21504 * 10 ^ 9 ∧
    StakeFall.windowTerm Preset.mainnet * (2 * Config.mainnet.CORE_SIZE.toNat) +
        2 * StakeFall.windowTerm Preset.mainnet * Config.mainnet.CORE_SIZE.toNat =
      43008 * 10 ^ 9 := by
  decide

end EthLib.Consensus.BalanceWeightsControl
