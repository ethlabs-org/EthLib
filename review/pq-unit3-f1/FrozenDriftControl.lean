module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# From PQ the frozen raise can leave an effective balance above both its old value and its balance

Arbitrary-state control for the upper drift lemmas of EffectiveKept, on one constructed PQ state.

The state is group 1's `q1` with the target's balance at 31.9 ETH, below its effective balance.

The target has no attester record, so it is a reserve validator, which spec dd4341ea7 still raises.

It is at epoch 10, on the minimal preset, and it is not a run from genesis.

`frozen_raise_survives_update` runs the pending consolidations, then the effective-balance update.

The pass moves 1 ETH to the target and raises its effective balance from 32 to 33 ETH.

The update keeps 33 ETH, since the balance of 32.9 ETH is within the downward band.

So the effective balance ends above the larger of its old value and its balance.
-/

namespace EthLib.Consensus.FrozenDriftControl

open Base Uint64 Serialization.Ssz

/-- A source that may withdraw at epoch 9: activation 0, exit 5, withdrawable 9. -/
def source : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 1000000000, false, 0, 0, 5, 9⟩

/-- An active target without a seat whose effective balance is the largest `UInt64`. -/
def target : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 18446744073709551615, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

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
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A closed PQ state at slot 80, epoch 10, with one pending consolidation from 0 to 1.

The target has 31.9 ETH, below its effective balance of 32 ETH, within the downward band. -/
def q0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[source, target] (fun h => absurd h (by decide))
  balances := ⟨#[1000000000, 31900000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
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
  pendingConsolidations := fun _ => ⟨#[⟨0, 1⟩], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[]⟩

/-- The same target with an effective balance of 32 ETH. -/
def smallTarget : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- `q0` with the target's effective balance at 32 ETH. -/
def q1 : BeaconState Preset.minimal .pq :=
  { q0 with validators := .ofData #[source, smallTarget] (fun h => absurd h (by decide)) }

/-- The pass raises the target to 33 ETH, and the update keeps it above 32.9 ETH and 32 ETH. -/
theorem frozen_raise_survives_update :
    ∃ consolidated updated,
      processPendingConsolidations q1 (by decide) = .ok consolidated ∧
      processEffectiveBalanceUpdates consolidated = .ok updated ∧
      q1.validators.data[1]?.map (·.effectiveBalance) = some 32000000000 ∧
      updated.balances.data[1]? = some 32900000000 ∧
      updated.validators.data[1]?.map (·.effectiveBalance) = some 33000000000 :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

#print axioms frozen_raise_survives_update

/-- The target of `q1` is a reserve validator at the current epoch. -/
theorem target_in_reserve :
    isReserveValidator q1 (by decide) 1 (getCurrentEpoch q1) = true := rfl

#print axioms target_in_reserve

end EthLib.Consensus.FrozenDriftControl
