import EthLib.Consensus.Transition.PqRegistrations
import PqRing.RegistrationKeysControl

/-!
# A pending target may register a consolidation

This is a control for pq-orbit-swarm task 401, at consensus-specs 233021b4f.

Before 233021b4f, a registration request of a pending target was ignored.

From 233021b4f it stores it.

The state `heze` is a constructed minimal Heze state at slot 80, not a run from genesis.

- Validator 0, the target `T`, is compounding and holds a self-registration.
- Validator 1, `S`, has `0x01` credentials and no registration.
- Validator 2, `X`, has `0x01` credentials and has started to exit.
  The queue holds the pending consolidation `X → S`.

`S` asks to consolidate into `T`, with zero data and a zero threshold.

- `overlap_stored`: the request stores the entry `S → T`, and the queue still holds `X → S`.

The code before 233021b4f leaves the state unchanged, so `overlap_stored` fails there.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.QueueOverlapControl

open Base RegistrationKeysControl

/-- `S`, with `0x01` credentials and 32 ETH. -/
def source : Validator := validatorWith 8 1 32000000000

/-- `X`, with `0x01` credentials, exiting at epoch 20. -/
def exiting : Validator := { validatorWith 7 1 32000000000 with exitEpoch := 20 }

/-- The Heze state with `T`, `S` and `X`, `T`'s self-registration and the pending `X → S`. -/
def heze : BeaconState Preset.minimal .hegota :=
  { RegistrationKeysControl.heze with
    validators := .ofData #[target, source, exiting] (fun h => absurd h (by decide))
    balances := ⟨#[64000000000, 32000000000, 32000000000], fun h => absurd h (by decide)⟩
    pendingConsolidations := fun _ => ⟨#[⟨2, 1⟩], fun h => absurd h (by decide)⟩
    validatorPqRegistrations := fun _ => ⟨#[⟨0, 0, keyData, 0, 70⟩]⟩ }

/-- `S`'s consolidation into `T`, with zero data and a zero threshold. -/
def request : ValidatorPQRegistrationRequest :=
  ⟨address, source.pubkey, Vector.replicate 72 0, target.pubkey, 0⟩

/-- What the test reads of the state after the request: the entries and the queue. -/
def reads (result : Except TransitionError (BeaconState Preset.minimal .hegota)) : Bool :=
  match result with
  | .ok after =>
    (after.validatorPqRegistrations (by decide)).data.toList.map
        (fun r => (r.validatorIndex, r.targetIndex)) == [(0, 0), (1, 0)] &&
      (after.pendingConsolidations (by decide)).data.toList.map
        (fun p => (p.sourceIndex, p.targetIndex)) == [(2, 1)]
  | .error _ => false

/-- The request of a pending target is stored, and the pending consolidation into it stays. -/
theorem overlap_stored :
    reads (processValidatorPqRegistrationRequest heze (by decide) request) = true := by
  decide +kernel

end EthLib.Consensus.QueueOverlapControl
