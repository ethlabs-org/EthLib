import EthLib.Consensus.Proofs.DirectSafety.Drift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInheritedCarries

/-!
# Both sides of a core-to-core consolidation count in the drift (pq-orbit-swarm task 480)

The a priori bound consumes `stateDrift`, which reads each key at its weights at `x` and at `y`.

An unslashed core source outside even the recent reference keys counts in `referenceLoss`.

A core target that is recent at `y` counts its rise in `referenceGain`.

So these two summands give a lower bound on the drift even when total core weight stays the same.

- `stateDrift_ge_of_transfer`: then the drift is at least twice `S`'s weight plus `T`'s rise.
- `stateDrift_ge_of_transfer_example`: two 32 ETH keys, `T` at 64 ETH at `y`: at least 96 ETH.
- `consolidationTerm_mainnet`: the term both laws need, `2 · k · n`.
  At 1,575 epochs it is 3,225,600 ETH.

This is endpoint arithmetic on two states, not a witness on a run from genesis.
-/

namespace EthLib.Consensus.CoreConsolidationDriftControl

open Base Cryptography.Bls DirectSafety Models.Network

variable {preset : Preset}

/-- If a source leaves the recent reference keys and a target is recent, the drift is at least both.

The source is an unslashed reference key at `x` and is not a recent reference key at `y`.

The target is a reference key at `x` and a recent reference key at `y`. -/
theorem stateDrift_ge_of_transfer {x y : ForkedBeaconState preset} {S T : BLSPubkey}
    (sourceRef : S ∈ refKeys x.state) (sourceUnslashed : ¬ SlashedAt y.state S)
    (sourceGone : S ∉ recentRefKeys y.state) (targetRef : T ∈ refKeys x.state)
    (targetRecent : T ∈ recentRefKeys y.state) :
    2 * effectiveWeight x.state S + (effectiveWeight y.state T - effectiveWeight x.state T) ≤
      stateDrift x y := by
  classical
  have loss : effectiveWeight x.state S ≤ referenceLoss x y := by
    unfold referenceLoss
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => effectiveWeight x.state k -
      Models.supported (recentRefKeys y.state) (effectiveWeight y.state) k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨sourceRef, sourceUnslashed⟩))
    simp [Models.supported, sourceGone]
  have gain : effectiveWeight y.state T - effectiveWeight x.state T ≤ referenceGain x y := by
    unfold referenceGain
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => effectiveWeight y.state k -
      Models.supported (refKeys x.state) (effectiveWeight x.state) k)
      (fun _ _ => Nat.zero_le _) targetRecent)
    simp [Models.supported, targetRef]
  unfold stateDrift
  omega

/-- The reviewer's endpoint example: two 32 ETH core keys, and the target at 64 ETH at `y`.

The drift is at least 96 ETH.

If only `S` and `T` are current at `x` and only `T` at `y`, core weight is 64 ETH at both ends. -/
theorem stateDrift_ge_of_transfer_example {x y : ForkedBeaconState preset} {S T : BLSPubkey}
    (sourceRef : S ∈ refKeys x.state) (sourceUnslashed : ¬ SlashedAt y.state S)
    (sourceGone : S ∉ recentRefKeys y.state) (targetRef : T ∈ refKeys x.state)
    (targetRecent : T ∈ recentRefKeys y.state)
    (sourceWeight : effectiveWeight x.state S = 32 * 10 ^ 9)
    (targetBefore : effectiveWeight x.state T = 32 * 10 ^ 9)
    (targetAfter : effectiveWeight y.state T = 64 * 10 ^ 9) :
    96 * 10 ^ 9 ≤ stateDrift x y := by
  have := stateDrift_ge_of_transfer sourceRef sourceUnslashed sourceGone targetRef targetRecent
  rw [sourceWeight, targetBefore, targetAfter] at this
  omega

/-- The weight-2 consolidation term on mainnet over 1,575 epochs, and its share of the core.

It is twice the consolidation churn at `pinCoreTotal`, 1,024 ETH, per epoch: 3,225,600 ETH.

At 8,192 ETH a seat the core of `CORE_SIZE` members holds 58,720,256 ETH.

The term is 549 basis points of that, and two thirds of it is 366 basis points.

At 2,048 ETH a seat the core holds 14,680,064 ETH.

The term is then 2,197 basis points, and two thirds of it is 1,464 basis points. -/
theorem consolidationTerm_mainnet :
    -- Twice the churn of one epoch, over 1,575 epochs.
    let term := 2 * pinConsolidationChurn Config.mainnet Preset.mainnet * 1575
    -- The core with every seat at Izar's maximum, and at Electra's.
    let full := Config.mainnet.CORE_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let electra :=
      Config.mainnet.CORE_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    -- The term.
    term = 3225600 * 10 ^ 9 ∧
      -- The two core totals.
      full = 58720256 * 10 ^ 9 ∧ electra = 14680064 * 10 ^ 9 ∧
      -- The shares of the core at Izar's maximum, in basis points.
      term * 10000 / full = 549 ∧ 2 * term * 10000 / (3 * full) = 366 ∧
      -- The shares of the core at Electra's maximum.
      term * 10000 / electra = 2197 ∧ 2 * term * 10000 / (3 * electra) = 1464 := by
  decide

end EthLib.Consensus.CoreConsolidationDriftControl
