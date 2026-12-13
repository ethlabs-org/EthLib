module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# From PQ the pending-consolidations stage changes the registry

Arbitrary-state control for `EpochStage.Edge.validators_eq`, on one constructed PQ state `q1`.

The state is at epoch 10, on the minimal preset, and it is not a run from genesis.

It is group 1's state, copied from `review/pq-unit3-requests/FrozenRaiseControl.lean`.

That file was retired after `99e3a6afe`.

Validator 0 is a source that may withdraw at epoch 9, with a balance of 1 ETH.

Validator 1 is an active target without a seat whose effective balance is 32 ETH.

One consolidation moves validator 0 to validator 1.

`pending_edge_changes_registry` shows that the stage succeeds on `q1` under any config and checks.

It raises the target's effective balance from 32 to 33 ETH, so it changes the registry.

The stage is none of the three that the old premise excluded, so the old form is false from PQ.

`pending_edge_excluded` shows that the restated premise excludes this stage at PQ.
-/

namespace EthLib.Consensus.EdgeValidatorsControl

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

/-- A closed PQ state at slot 80, epoch 10, with one pending consolidation from 0 to 1. -/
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
  balances := ⟨#[1000000000, 1000000000], fun h => absurd h (by decide)⟩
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

/-- On `q1` the stage succeeds, is none of the three old exclusions, and changes the registry.

The target rises from 32 to 33 ETH. -/
theorem pending_edge_changes_registry (config : Config) (checks : SignatureChecks) :
    ∃ after, EpochStage.Edge config checks .pendingConsolidations q1 after ∧
      (EpochStage.pendingConsolidations ≠ .registry ∧
        EpochStage.pendingConsolidations ≠ .pendingDeposits ∧
        EpochStage.pendingConsolidations ≠ .effectiveBalances) ∧
      q1.validators.data[1]?.map (·.effectiveBalance) = some 32000000000 ∧
      after.validators.data[1]?.map (·.effectiveBalance) = some 33000000000 ∧
      after.validators ≠ q1.validators :=
  ⟨_, rfl, ⟨nofun, nofun, nofun⟩, rfl, rfl, fun same => by
    have read := congrArg (fun vs => vs.data[1]?.map (·.effectiveBalance)) same
    exact absurd read (by decide)⟩

#print axioms pending_edge_changes_registry

/-- At PQ the restated premise of `validators_eq` excludes the pending-consolidations stage. -/
theorem pending_edge_excluded :
    ¬ (EpochStage.pendingConsolidations ≠ .registry ∧
      EpochStage.pendingConsolidations ≠ .pendingDeposits ∧
      EpochStage.pendingConsolidations ≠ .effectiveBalances ∧
      (Fork.pq ≤ Fork.pq → EpochStage.pendingConsolidations ≠ .pendingConsolidations)) :=
  fun other => other.2.2.2 (Nat.le_refl _) rfl

#print axioms pending_edge_excluded

end EthLib.Consensus.EdgeValidatorsControl
