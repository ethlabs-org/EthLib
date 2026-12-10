module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Reserve

/-!
# Proofs: the PQ effective balance cap

The effective balance update takes its cap from `effectiveBalanceCapOf` on the validator it read.
The sweep takes it from `getEffectiveBalanceCap`, which first looks the validator up in the registry.
In both, `hasSeat` reads the registry for the exit test.
At a position below `2^64` both give the same cap.
-/

public section

namespace EthLib.Consensus

variable {preset : Preset} {fork : Base.Fork}

/-- At a position below `2^64` that holds `validator`, PQ `get_effective_balance_cap`
(spec [03c95d358]) is `effectiveBalanceCapOf` of that validator.

[03c95d358]: https://github.com/ethlabs-org/consensus-specs/blob/03c95d358cae1252f9adb5f071f339b095db0400/specs/_features/pq/beacon-chain.md#new-get_effective_balance_cap
-/
theorem effectiveBalanceCapOf_eq {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {index : Nat} {validator : Validator} (small : index < 2 ^ 64)
    (found : state.validators.data[index]? = some validator) :
    getEffectiveBalanceCap state pq index.toUInt64 =
      .ok (effectiveBalanceCapOf state pq index.toUInt64 validator) := by
  simp only [getEffectiveBalanceCap, EthLib.Base.Uint64.toNat_toUInt64 small, found]
  rfl

end EthLib.Consensus
