import EthLib.Consensus.Transition.StateTransition

/-!
# From PQ, a validator that exits at once can be activated after its exit

Arbitrary-state control for ActivationExitOrder on the ring (lane E).

It runs on the minimal preset and config, and it is not a run from genesis.

On the ring, take a new validator whose deposit appends no registration.

`applyPendingDeposit` gives it `exitEpoch := e` at once (Operations.lean, the `mayEnter` branch).

It also gives it `withdrawableEpoch := e + MIN_VALIDATOR_WITHDRAWABILITY_DELAY` at once.

It leaves its eligibility and activation epochs at `FAR_FUTURE_EPOCH`.

The registry pass, Electra's at PQ on the ring, never reads the exit epoch to queue or activate:

- `queues_after_exit`: at epoch 10 the pass queues validator 0, which exited at 10 with 32 ETH.
  Its eligibility epoch becomes 11.
- `activates_after_exit`: in `sA`, at epoch 20 with 12 finalized, the epoch 11 is finalized.
  The pass then activates validator 0 at 25, after its exit 10.
  So `activation ≤ exit` fails for it.
  The PQ exception for a validator never activated fails too.
-/

namespace EthLib.Consensus.ExitAtOnceControl

open Base Uint64 Serialization.Ssz

/-- Activation no later than exit, or no activation at all.

This is the order with the PQ exception for a validator that was never activated.

The exception is `PqUnqueuedExit`'s first arm. -/
def ordered (s : BeaconState Preset.minimal .pq) : Bool :=
  s.validators.data.toList.all fun v =>
    decide (v.activationEpoch ≤ v.exitEpoch) || v.activationEpoch == FAR_FUTURE_EPOCH

/-- A validator that exited at once at epoch 10 with 32 ETH. -/
def exitedAtOnce : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 32000000000, false, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, 10, 266⟩

/-- An active validator with 32 ETH. -/
def seated : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A PQ state at slot 80, epoch 10, finalized 8.

Validator 0 exited at once at epoch 10 with 32 ETH.

It has no registration, no eligibility or activation epoch, exit 10 and withdrawable 266. -/
def s0 : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[exitedAtOnce, seated] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun h => absurd h.2 (by decide)
  nextSyncCommittee := fun h => absurd h.2 (by decide)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 9
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ =>
    ⟨#[⟨1, Vector.replicate 64 2⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0

/-- Ten epochs on, with its place in the queue (eligibility 11) finalized at 12. -/
def sA : BeaconState Preset.minimal .pq :=
  { s0 with
    slot := 160
    finalizedCheckpoint := ⟨12, Vector.replicate 32 0⟩
    validators := .ofData #[{ exitedAtOnce with activationEligibilityEpoch := 11 }, seated]
      (fun h => absurd h (by decide)) }

/-- The epoch fields of validator 0 after a step: eligibility, activation, exit. -/
def epochsOf {ε : Type} : Except ε (BeaconState Preset.minimal .pq) → Option (Epoch × Epoch × Epoch)
  | .ok t => t.validators.data[0]?.map fun v => (v.activationEligibilityEpoch, v.activationEpoch,
      v.exitEpoch)
  | .error _ => none

/-- At epoch 10 the registry pass queues validator 0 although it exited at 10. -/
theorem queues_after_exit :
    epochsOf (processRegistryUpdates Config.minimal s0) =
      some (11, FAR_FUTURE_EPOCH, 10) := by
  decide +kernel

/-- Once its eligibility is finalized, the pass activates it at 25, after its exit at 10. -/
theorem activates_after_exit :
    ordered sA = true ∧
      epochsOf (processRegistryUpdates Config.minimal sA) = some (11, 25, 10) ∧
      (match processRegistryUpdates Config.minimal sA with
        | .ok t => ordered t
        | .error _ => true) = false := by
  decide +kernel

end EthLib.Consensus.ExitAtOnceControl

