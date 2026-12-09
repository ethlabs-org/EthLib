module

public import EthLib.Consensus.Proofs.DirectSafety.Cohorts

/-!
# From PQ the active count misses the reserves that the window counts

Arbitrary-state control for `Run.windowAssignments_le_initial_add_new`, on the minimal preset.
The state is constructed; it is not a run from genesis.

In `s0` at epoch 10, X (index 1) and the holder (index 2) are active and have no attester record,
so both are reserves. On the empty run at `s0` the window counts both, the old right side is 0,
and the new right side is 2.
-/

namespace EthLib.Consensus.WindowPqControl

open Base Uint64 Serialization.Ssz

/-- An active validator with compounding credentials and 32 ETH. -/
def holder : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A withdrawable source with 10 ETH. -/
def srcA : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 10000000000, false, 0, 0, 0, 0⟩

/-- A reserve validator, active at epoch 10 and withdrawable at epoch 11, with 1 ETH effective.
-/
def resX : Validator :=
  ⟨⟨Vector.replicate 48 6⟩, Vector.replicate 32 2, 1000000000, false, 0, 0, 11, 11⟩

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

/-- A closed PQ state at slot 80, epoch 10, with three validators, no attester record and three
queued consolidations: A to X, then X to C twice. -/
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
  validators := .ofData #[srcA, resX, holder] (fun h => absurd h (by decide))
  balances := ⟨#[10000000000, 100000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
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
  pendingConsolidations := fun _ => ⟨#[⟨0, 1⟩, ⟨1, 2⟩, ⟨1, 2⟩], fun h => absurd h (by decide)⟩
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


/-- The window assignments of the empty run at `s0`. -/
def window : Nat :=
  ((Finset.range s0.validators.data.size).filter fun i =>
    (s0.validators.data[i]?).any (·.activationEpoch != FAR_FUTURE_EPOCH) &&
      (s0.validators.data[i]?).all fun w => w.activationEpoch == FAR_FUTURE_EPOCH ||
        decide (getCurrentEpoch s0 < w.exitEpoch)).card

/-- The scheduled activations at `s0`. -/
def scheduled : Nat :=
  s0.validators.data.toList.countP fun v =>
    decide (getCurrentEpoch s0 < v.activationEpoch) && v.activationEpoch != FAR_FUTURE_EPOCH

/-- The new assignments of the empty run at `s0`. -/
def assigned : Nat :=
  ((Finset.range s0.validators.data.size).filter fun i =>
    (s0.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH = FAR_FUTURE_EPOCH ∧
      (s0.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
        FAR_FUTURE_EPOCH).card

theorem window_eq : window = 2 := by decide +kernel
theorem active_eq : DirectSafety.activeCount s0 = 0 := by
  simp [DirectSafety.activeCount, getActiveValidatorIndices, getAttesterIndices, s0]
theorem scheduled_eq : scheduled = 0 := by decide +kernel
theorem assigned_eq : assigned = 0 := by decide +kernel
theorem positions_eq : activePositionCount s0 = 2 := by decide +kernel

/-- The old right side is 0 and the window is 2; the new right side is 2. -/
theorem counts :
    window = 2 ∧ DirectSafety.activeCount s0 = 0 ∧ scheduled = 0 ∧ assigned = 0 ∧
      activePositionCount s0 = 2 :=
  ⟨window_eq, active_eq, scheduled_eq, assigned_eq, positions_eq⟩

/-- The old form fails at `s0`: the window exceeds the old right side. -/
theorem old_fails :
    ¬ window ≤ DirectSafety.activeCount s0 + scheduled + assigned := by
  rw [window_eq, active_eq, scheduled_eq, assigned_eq]
  decide

#print axioms counts
#print axioms old_fails

end EthLib.Consensus.WindowPqControl
