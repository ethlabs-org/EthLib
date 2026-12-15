import EthLib.Consensus.Transition.UpgradeMerge
import PqRing.RegistrationKeysControl

/-!
# The upgrade merges a consolidation only between active validators

This is a control for pq-orbit-swarm task 401, at consensus-specs fe6624861.

Before fe6624861, the merge loop of the upgrade applied a pair whose source was not yet active.

From fe6624861 it skips the pair unless both its source and its target are active.

The state `heze` is a constructed minimal Heze state at slot 80, epoch 10, not a run from genesis.

- Validator 0, the target `T`, is active and compounding, and its position recorded a threshold.
- Validator 1, `P`, has `0x01` credentials and is pending: its activation epoch is 20.
- Validator 2, `S`, has `0x01` credentials and is active.

The control runs one pass of the merge loop, `applyCappedConsolidation`, on each pair into `T`.

- `pending_skipped`: the pass skips `P → T`, and the state stays.
- `active_applied`: the pass applies `S → T` with all 32 ETH of `S`, so `T` holds 96 ETH.
  It shows that the skip in `pending_skipped` comes from `P`'s activity.

The code before fe6624861 applies `P → T`, so `pending_skipped` fails there.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.ActiveMergeControl

open Base RegistrationKeysControl

/-- `P`, with `0x01` credentials and 32 ETH, active only from epoch 20. -/
def pending : Validator := { validatorWith 8 1 32000000000 with activationEpoch := 20 }

/-- `S`, with `0x01` credentials and 32 ETH, active. -/
def active : Validator := validatorWith 7 1 32000000000

/-- The Heze state with `T`, `P` and `S`. -/
def heze : BeaconState Preset.minimal .hegota :=
  { RegistrationKeysControl.heze with
    validators := .ofData #[target, pending, active] (fun h => absurd h (by decide))
    balances := ⟨#[64000000000, 32000000000, 32000000000], fun h => absurd h (by decide)⟩ }

/-- `T`'s position, 0, recorded a threshold of 2,048 ETH. -/
def thresholds : Std.TreeMap Nat Gwei := (∅ : Std.TreeMap Nat Gwei).insert 0 2048000000000

/-- What a pass leaves: the applied transfers and `T`'s balance.

From b2ac52cef a transfer carries its amount. -/
def reads (result : Except AccessorError
    (BeaconState Preset.minimal .hegota × List (ValidatorIndex × ValidatorIndex × Gwei))) :
    List (ValidatorIndex × ValidatorIndex × Gwei) × Option Gwei :=
  match result with
  | .ok (after, applied) => (applied, after.balances.data[0]?)
  | .error _ => ([], none)

/-- The pass skips the pending source `P`, and `T` keeps 64 ETH. -/
theorem pending_skipped :
    reads (applyCappedConsolidation thresholds (heze, []) (1, 0)) = ([], some 64000000000) := by
  decide +kernel

/-- The pass applies the active source `S`, moving its 32 ETH, and `T` holds 96 ETH. -/
theorem active_applied :
    reads (applyCappedConsolidation thresholds (heze, []) (2, 0)) =
      ([(2, 0, 32000000000)], some 96000000000) := by
  decide +kernel

end EthLib.Consensus.ActiveMergeControl
