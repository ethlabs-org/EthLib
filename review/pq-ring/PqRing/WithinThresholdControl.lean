import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import PqRing.RegistrationKeysControl

/-!
# Controls for the effective balance within the sweep threshold from PQ

These are controls for pq-orbit-swarm task 398.

`effectiveWithinThreshold` states that from PQ every effective balance is at most its own cap.

For a compounding validator that cap is its sweep threshold.

The EffectiveFall statements drop their allowance for a voter above its cap on that basis.

- `raise_reaches_effective`: the upgrade raises a registered threshold to the effective balance.
  That is the third loop of the pass, fork.md :194–203 at 60f972c2b.
  The state `heze` is a constructed minimal Heze state, not a run from genesis.
  Validator 0 has compounding credentials, 64 ETH and a self-registration at 32 increments.
  The pass returns threshold 64 ETH for it, not the 32 ETH it recorded.
  Without the raise, its 64 ETH would sit above its threshold at the first PQ state.
- `fall_above_threshold`: a validator above its cap falls to it, far beyond its balance's fall.
  Take threshold 32 ETH, effective balance 2,048 ETH and balance 2,047 ETH: the band is left.
  The effective balance becomes 32 ETH: a fall of 2,016 ETH for a balance fall of 1 ETH.
  The EffectiveFall statements bound a fall by what the balance lost.
  So without `effectiveWithinThreshold` they need the term that charges the whole effective balance.

Both are mechanism controls: they also hold on the base, and check what the proofs rest on.

- `compounding_within_threshold`: a typed example of the strengthened bound.
  It takes any compounding member of a PQ state reached from genesis.
  It reads `effectiveWithinThreshold` from `CapOrder` alone.
  It concludes `effective_balance ≤ sweep_threshold`.
  On the base it does not compile: the bound there needs `MaxEffectiveBalancesAligned` and liveness.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.WithinThresholdControl

open Base RegistrationKeysControl

/-- A compounding validator with 64 ETH. -/
def raised : Validator := validatorWith 9 2 64000000000

/-- The Heze state of `RegistrationKeysControl` with one validator, registered at 32 increments. -/
def heze : BeaconState Preset.minimal .hegota :=
  { RegistrationKeysControl.heze with
    validators := .ofData #[raised] (fun h => absurd h (by decide))
    balances := ⟨#[64000000000], fun h => absurd h (by decide)⟩
    validatorPqRegistrations := fun _ => ⟨#[⟨0, 0, keyData, 32, 70⟩]⟩ }

/-- What the test reads of the pass: the threshold of position 0 and the effective balance. -/
def reads (result : Except AccessorError
    (BeaconState Preset.minimal .hegota × Std.TreeMap Nat Gwei)) : Bool :=
  match result with
  | .ok (merged, thresholds) =>
    thresholds[0]? == some 64000000000 &&
      (merged.validators.data[0]?.map (·.effectiveBalance)) == some 64000000000
  | .error _ => false

/-- The pass raises the recorded threshold of 32 ETH to the effective balance of 64 ETH. -/
theorem raise_reaches_effective : reads (processValidatorPqRegistrations heze) = true := by
  decide +kernel

/-- At threshold 32 ETH, an effective balance of 2,048 ETH falls to 32 ETH; the balance fell 1 ETH.
-/
theorem fall_above_threshold :
    updatedEffectiveBalance Preset.minimal 32000000000 2047000000000 2048000000000 =
      .ok 32000000000 := by
  decide +kernel

/-- From `CapOrder` alone, a compounding member of a PQ state is within its threshold.

The state is reached from genesis, and the member may have exited. -/
theorem compounding_within_threshold {preset : Preset} {config : Config}
    {checks : SignatureChecks} {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) (caps : CapOrder preset) (pq : .pq ≤ x.fork)
    {v : Validator} (member : v ∈ x.state.validators.data)
    (compounding : hasCompoundingWithdrawalCredential v = true) :
    v.effectiveBalance ≤ v.sweepThreshold := by
  have bound := effectiveWithinThreshold run genesis caps pq v member
  simpa only [withdrawalMaxEffectiveBalance, decide_eq_true pq, compounding, Bool.and_self,
    ↓reduceIte] using bound

end EthLib.Consensus.WithinThresholdControl
