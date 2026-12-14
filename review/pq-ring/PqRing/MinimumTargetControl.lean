import EthLib.Consensus.Proofs.Transition.UpgradePq
import PqRing.RegistrationKeysControl

/-!
# A `0x01` target that keeps its credentials at the minimum threshold takes no consolidation

This is a control for pq-orbit-swarm task 382, second part.

At consensus-specs 60f972c2b, the first loop of `process_validator_pq_registrations` skips one case.

It keeps a self-registered `0x01` validator at `MIN_ACTIVATION_BALANCE` (fork.md :175–177).

It records no threshold for that validator.

The second loop skips a consolidation into a target without a threshold (fork.md :186–187).

The state `heze` is a constructed minimal Heze state at slot 80, not a run from genesis.

- Validator 0, the target, has `0x01` credentials, 32 ETH, and a self-registration at 32 increments.
- Validator 1, the source, has `0x01` credentials and 32 ETH.
  Its consolidation entry names validator 0, with the target's PQ data and threshold.
- Validator 2 has no registration.

Their balances sum to 64 ETH, below the PQ cap, and the target holds a self-registration.

- `pair_selected`: `getConsolidationTargets` selects the pair `(1, 0)`.
- `minimum_target_skipped`: no consolidation is applied.
- `balances_kept`: the pass keeps every balance, and the target keeps its `0x01` credentials.

The pass before 60f972c2b applied the pair, so `minimum_target_skipped` fails there.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.MinimumTargetControl

open Base RegistrationKeysControl

/-- The target, with `0x01` credentials and 32 ETH. -/
def target : Validator := validatorWith 9 1 32000000000

/-- The source, with `0x01` credentials and 32 ETH. -/
def source : Validator := validatorWith 8 1 32000000000

/-- A validator without a registration. -/
def other : Validator := validatorWith 7 1 32000000000

/-- The Heze state of `RegistrationKeysControl` with these validators and two registrations.

The target registers itself at 32 increments.

The source registers into the target with the same data and threshold. -/
def heze : BeaconState Preset.minimal .hegota :=
  { RegistrationKeysControl.heze with
    validators := .ofData #[target, source, other] (fun h => absurd h (by decide))
    balances := ⟨#[32000000000, 32000000000, 32000000000], fun h => absurd h (by decide)⟩
    validatorPqRegistrations := fun _ => ⟨#[⟨0, 0, keyData, 32, 70⟩, ⟨1, 0, keyData, 32, 70⟩]⟩ }

/-- The pair of the source and the target is selected. -/
theorem pair_selected : getConsolidationTargets heze = [(1, 0)] := by
  decide +kernel

/-- The target recorded no threshold, so the pair is skipped. -/
theorem minimum_target_skipped : appliedConsolidations heze = [] := by
  decide +kernel

/-- What the test reads of the state that the pass leaves: the balances and the target's prefix. -/
def reads (result : Except AccessorError (BeaconState Preset.minimal .hegota)) : Bool :=
  match result with
  | .ok merged =>
    merged.balances.data.toList == [32000000000, 32000000000, 32000000000] &&
      (merged.validators.data[0]?.map (·.withdrawalCredentials[0])) ==
        some ETH1_ADDRESS_WITHDRAWAL_PREFIX[0]
  | .error _ => false

/-- The pass succeeds, keeps every balance, and keeps the target's `0x01` credentials. -/
theorem balances_kept : reads (mergeConsolidationRegistrations heze) = true := by
  decide +kernel

end EthLib.Consensus.MinimumTargetControl
