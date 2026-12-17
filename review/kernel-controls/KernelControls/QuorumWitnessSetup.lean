import PqRing.BoundaryControl

/-!
# The config and the Heze state of the honest core quorum witness

Shared by the modules of the witness of pq-orbit-swarm task 465.

`cfg` is `Config.minimal` with two churn constants changed and the PQ fork at epoch 10.

`MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA` is one increment and `CHURN_LIMIT_QUOTIENT_GLOAS` is 256.

So the core churn read at a total active balance of 256 ETH is 1 ETH.

It is not a member of the minimal `Config.ScheduledFrom` family.

`heze` is the constructed Heze state of task 354's `BoundaryControl`, at slot 80.

It differs from it in four fields.

Its eight validators and balances are at 32 ETH, and all eight registrations are plain.

Its latest block header has a state root that is not zero.

That root keeps `processSlot` from writing the root of a whole state into the header.

It is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.QuorumWitness

open Base

/-- A validator at 32 ETH, active from epoch 0 and not exiting, with compounding credentials. -/
def light (key : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- The minimal config with a core churn of one increment at small stake, PQ at epoch 10.

Izar starts with PQ, so the slot that reaches epoch 10 upgrades Heze to Izar, then to PQ. -/
def cfg : Config := { Config.minimal with
  MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := 1000000000
  CHURN_LIMIT_QUOTIENT_GLOAS := 256
  IZAR_FORK_EPOCH := 10
  PQ_FORK_EPOCH := 10 }

/-- The Heze state at slot 80 with eight registered validators at 32 ETH. -/
def heze : BeaconState Preset.minimal .hegota := { BoundaryControl.heze with
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 7,
    Vector.replicate 32 8⟩
  validators := .ofData #[light 1, light 2, light 3, light 4, light 5, light 6, light 7, light 8]
    (fun h => absurd h (by decide))
  balances := ⟨Array.replicate 8 32000000000, fun h => absurd h (by decide)⟩
  validatorPqRegistrations := fun _ =>
    ⟨((List.range 8).map BoundaryControl.registration).toArray⟩ }

end EthLib.Consensus.QuorumWitness
