import EthLib.Consensus.Proofs.Transition.UpgradePq
import PqRing.RegistrationKeysControl

/-!
# The upgrade's merge fills a target to the PQ cap and leaves the source a remainder

This is a control for pq-orbit-swarm task 460, at consensus-specs b2ac52cef.

From b2ac52cef the merge loop moves `min(balance[S], MAX_EFFECTIVE_BALANCE_PQ − balance[T])`.

It skips a pair whose target is at or above that cap, 8,192 ETH.

The source's effective balance becomes `min(old, rem − rem % INC)`, where `rem` is what it keeps.

Only a source left with nothing exits in the merge; one with a remainder keeps its epochs.

`compute_validators` then exits a source without a surviving self-registration at `min(old, F)`.

The states are constructed minimal Heze states at slot 80, epoch 10, not runs from genesis.

Each holds validator 0, the target `T`, compounding with a self-registration.

Validator 1, the source `S`, has `0x01` credentials and a consolidation entry into `T`.

The second stage applies `upgradePqValidator`, the step of `compute_validators` for one validator.

The partial fill, with `T` at 8,191 ETH and `S` at 32.5 ETH, effective balance 32 ETH:
- `partial_transfer`: the merge moves 1 ETH from `S` to `T`.
- `partial_merged`: after the merge `T` holds 8,192 ETH and `S` keeps 31.5 ETH.
  The third loop reprices `T`, an applied target, to an effective balance of 8,192 ETH.
  `S`'s effective balance is 31 ETH, the remainder in whole increments.
  Its exit and withdrawable epochs stay at `FAR_FUTURE_EPOCH`.
- `partial_computed`: `S` has no self-registration, so `compute_validators` exits it at 10.
  It is unslashed with a far withdrawable epoch, so it is withdrawable at `10 + 2^14`.
  Its effective balance stays 31 ETH; the check does not read the balance.

The skip at the cap, with `T` at 8,192 ETH and effective balance 64 ETH:
- `cap_skipped`: the merge applies no transfer.
- `cap_merged`: `T` keeps 8,192 ETH and its effective balance of 64 ETH.
  `S` keeps 32 ETH.
- `cap_computed`: `compute_validators` keeps `T`'s effective balance of 64 ETH.

The collision, the partial fill with a self-registration of `S` as well:
- `collision_registered`: `S`'s index is registered after the merge.
- `collision_computed`: `compute_validators` keeps `S`'s epochs at `FAR_FUTURE_EPOCH`.
  So the exit of a partial source needs the absence of a surviving self-registration.

The code before b2ac52cef skips the partial pair, so `partial_transfer` fails there.

There `T` and `S` together exceed 8,193 ETH, the old limit.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.PartialFillControl

open Base RegistrationKeysControl

/-- One ETH in Gwei. -/
def eth : Gwei := 1000000000

/-- `T`, compounding, with effective balance 64 ETH. -/
def target : Validator := validatorWith 9 2 (64 * eth)

/-- `S`, with `0x01` credentials and effective balance 32 ETH. -/
def source : Validator := validatorWith 8 1 (32 * eth)

/-- Other PQ data, for a self-registration of `S`. -/
def otherData : Vector UInt8 72 := Vector.replicate 72 4

/-- The Heze state with `T` and `S` at the given balances and registrations. -/
def hezeWith (targetBalance sourceBalance : Gwei)
    (registrations : Array ValidatorPQRegistration) : BeaconState Preset.minimal .hegota :=
  { RegistrationKeysControl.heze with
    validators := .ofData #[target, source] (fun h => absurd h (by decide))
    balances := ⟨#[targetBalance, sourceBalance], fun h => absurd h (by decide)⟩
    validatorPqRegistrations := fun _ => ⟨registrations⟩ }

/-- `T` registers itself, and `S` registers a consolidation into `T`. -/
def registrations : Array ValidatorPQRegistration :=
  #[⟨0, 0, keyData, 0, 70⟩, ⟨1, 0, keyData, 0, 70⟩]

/-- The partial fill: `T` at 8,191 ETH, `S` at 32.5 ETH. -/
def partialFill : BeaconState Preset.minimal .hegota :=
  hezeWith (8191 * eth) (32500000000) registrations

/-- The skip at the cap: `T` at 8,192 ETH, `S` at 32 ETH. -/
def atCap : BeaconState Preset.minimal .hegota :=
  hezeWith (8192 * eth) (32 * eth) registrations

/-- The collision: the partial fill, with a self-registration of `S` as well. -/
def collision : BeaconState Preset.minimal .hegota :=
  hezeWith (8191 * eth) (32500000000) (registrations.push ⟨1, 1, otherData, 0, 70⟩)

/-- What the merge leaves at one index: its balance, effective balance, and two epochs. -/
def readAt (result : Except AccessorError (BeaconState Preset.minimal .hegota)) (i : Nat) :
    Option (Gwei × Gwei × Epoch × Epoch) :=
  match result with
  | .ok merged =>
    match merged.balances.data[i]?, merged.validators.data[i]? with
    | some b, some v => some (b, v.effectiveBalance, v.exitEpoch, v.withdrawableEpoch)
    | _, _ => none
  | .error _ => none

/-- What `compute_validators` leaves of one merged record, unregistered or registered.

It reads the effective balance and the two epochs. -/
def computedAt (result : Except AccessorError (BeaconState Preset.minimal .hegota)) (i : Nat)
    (registered : Bool) : Option (Gwei × Epoch × Epoch) :=
  match result with
  | .ok merged =>
    match merged.validators.data[i]? with
    | some v =>
      match upgradePqValidator 10 Config.minimal.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
          registered v with
      | .ok w => some (w.effectiveBalance, w.exitEpoch, w.withdrawableEpoch)
      | .error _ => none
    | none => none
  | .error _ => none

/-! ## The partial fill -/

/-- The merge moves 1 ETH from `S` to `T`, which then holds the cap. -/
theorem partial_transfer : appliedTransfers partialFill = [(1, 0, eth)] := by
  decide +kernel

/-- After the merge `T` holds 8,192 ETH, and `S` keeps 31.5 ETH at effective balance 31 ETH.

The transfer raises `T`'s balance by 1 ETH.

The third loop then reprices `T`, an applied target, from 64 ETH to 8,192 ETH of effective balance.

`S` keeps its epochs, since it is not drained. -/
theorem partial_merged :
    readAt (mergeConsolidationRegistrations partialFill) 0 =
        some (8192 * eth, 8192 * eth, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH) ∧
      readAt (mergeConsolidationRegistrations partialFill) 1 =
        some (31500000000, 31 * eth, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH) := by
  decide +kernel

/-- `S` has no self-registration, so `compute_validators` exits it at 10.

It is unslashed with a far withdrawable epoch, so it is withdrawable at `10 + 2^14`.

Its effective balance stays 31 ETH. -/
theorem partial_computed :
    (pqRegisteredIndices partialFill).contains 1 = false ∧
      computedAt (mergeConsolidationRegistrations partialFill) 1 false =
        some (31 * eth, 10, (10 + 2 ^ 14 : Nat).toUInt64) := by
  decide +kernel

/-! ## The skip at the cap -/

/-- A target at the cap takes no transfer. -/
theorem cap_skipped : appliedTransfers atCap = [] := by
  decide +kernel

/-- `T` keeps 8,192 ETH and its lower effective balance of 64 ETH, and `S` keeps 32 ETH. -/
theorem cap_merged :
    readAt (mergeConsolidationRegistrations atCap) 0 =
        some (8192 * eth, 64 * eth, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH) ∧
      readAt (mergeConsolidationRegistrations atCap) 1 =
        some (32 * eth, 32 * eth, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH) := by
  decide +kernel

/-- `T` is registered, and `compute_validators` keeps its effective balance of 64 ETH. -/
theorem cap_computed :
    (pqRegisteredIndices atCap).contains 0 = true ∧
      computedAt (mergeConsolidationRegistrations atCap) 0 true =
        some (64 * eth, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH) := by
  decide +kernel

/-! ## The collision -/

/-- `S` keeps a self-registration, and the merge still moves 1 ETH from it. -/
theorem collision_registered :
    (pqRegisteredIndices collision).contains 1 = true ∧
      appliedTransfers collision = [(1, 0, eth)] := by
  decide +kernel

/-- `compute_validators` keeps a registered `S`, so its epochs stay at `FAR_FUTURE_EPOCH`. -/
theorem collision_computed :
    computedAt (mergeConsolidationRegistrations collision) 1 true =
      some (31 * eth, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH) := by
  decide +kernel

end EthLib.Consensus.PartialFillControl
