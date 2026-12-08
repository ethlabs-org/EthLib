module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations

/-!
# A PQ booking can leave a queued partial withdrawal without an activation epoch

Arbitrary-state control, at the level of one `moveToActiveValidator` step, which the refill and
the PQ admissions call. One constructed PQ state `p0` at epoch 10, on the minimal preset. It is
not a run from genesis.

Validator 0 is a replaced signer (activation 0 below its handover epoch 5, no exit) with one
queued partial withdrawal. The earliest consolidation epoch is `FAR_FUTURE_EPOCH`, so the churn
queue books the activation at `FAR_FUTURE_EPOCH`.

`booking_unassigns_partial` shows that the step succeeds and that the validator of the queued
partial withdrawal ends with activation `FAR_FUTURE_EPOCH`. That refutes, for this step,
ValidatorStep's `AssignedPartials` (each queued partial withdrawal has an assigned activation) at
PQ. Reaching a cursor of `FAR_FUTURE_EPOCH` on a run is not shown.

`booking_schedules_underfunded` needs no far cursor: the same signer with a balance of 31.5 ETH,
below its effective balance, is scheduled at epoch 15. That refutes `ScheduledFree` for the step.
A replaced signer whose balance fell below its effective balance is not shown on a run.

`booking_unassigns_underfunded` combines both: at the far cursor the underfunded signer ends
unassigned with an eligibility epoch, which refutes `UnassignedEligibleBalance` for the step.
-/

namespace EthLib.Consensus.PqBookingControl

open Base Uint64 Serialization.Ssz

/-- A replaced signer: activation 0, handover epoch 5, no exit. -/
def signer : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 32000000000, false, 5, 0, FAR_FUTURE_EPOCH,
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
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A closed PQ state at slot 80, epoch 10: validator 0 is a replaced signer with a queued
partial withdrawal, and the earliest consolidation epoch is `FAR_FUTURE_EPOCH`. -/
def p0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[signer] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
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
  consolidationBalanceToConsume := fun _ => 64000000000
  earliestConsolidationEpoch := fun _ => FAR_FUTURE_EPOCH
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[⟨0, 1000000000, 20⟩], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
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

/-- The state `p0` with the earliest consolidation epoch at 0 and the signer's balance at
31.5 ETH, below its effective balance of 32 ETH. -/
def p1 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[signer] (fun h => absurd h (by decide))
  balances := ⟨#[31500000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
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
  consolidationBalanceToConsume := fun _ => 64000000000
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[⟨0, 1000000000, 20⟩], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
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

/-- With an ordinary cursor, the booking schedules the underfunded replaced signer at epoch 15,
more than one epoch ahead of epoch 10. That refutes, for this step, ValidatorStep's
`ScheduledFree` at PQ: a scheduled validator more than an epoch ahead holds a balance of at least
its effective balance. -/
theorem booking_schedules_underfunded :
    ∃ t epoch, PqDeposits.moveToActiveValidator 64000000000 p1 (by decide) 0 32000000000 9 =
        .ok (t, epoch) ∧
      t.validators.data[0]?.map (fun v => (v.activationEpoch, v.effectiveBalance)) =
        some (15, 32000000000) ∧
      t.balances.data[0]? = some 31500000000 ∧ getCurrentEpoch t = 10 := by
  refine ⟨_, _, rfl, rfl, rfl, rfl⟩

#print axioms booking_schedules_underfunded

/-- The booking of validator 0's activation at a churn of 64 ETH. -/
theorem booking_unassigns_partial :
    ∃ t epoch, PqDeposits.moveToActiveValidator 64000000000 p0 (by decide) 0 32000000000 9 =
        .ok (t, epoch) ∧
      (∃ entry ∈ (p0.pendingPartialWithdrawals (by decide)).data.toList,
        entry.validatorIndex = 0) ∧
      (t.pendingPartialWithdrawals (by decide)) = (p0.pendingPartialWithdrawals (by decide)) ∧
      p0.validators.data[0]?.map (·.activationEpoch) = some 0 ∧
      t.validators.data[0]?.map (·.activationEpoch) = some FAR_FUTURE_EPOCH := by
  refine ⟨_, _, rfl, ⟨_, List.mem_singleton.mpr rfl, rfl⟩, rfl, rfl, rfl⟩

#print axioms booking_unassigns_partial

/-- The state `p0` with the signer's balance at 31.5 ETH, below its effective balance. -/
def p2 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[signer] (fun h => absurd h (by decide))
  balances := ⟨#[31500000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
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
  consolidationBalanceToConsume := fun _ => 64000000000
  earliestConsolidationEpoch := fun _ => FAR_FUTURE_EPOCH
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[⟨0, 1000000000, 20⟩], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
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

/-- With a far cursor, the underfunded replaced signer ends with no activation epoch, an
eligibility epoch and a balance below its effective balance. That refutes, for this step,
ValidatorStep's `UnassignedEligibleBalance` at PQ. -/
theorem booking_unassigns_underfunded :
    ∃ t epoch, PqDeposits.moveToActiveValidator 64000000000 p2 (by decide) 0 32000000000 9 =
        .ok (t, epoch) ∧
      t.validators.data[0]?.map
          (fun (v : Validator) => (v.activationEpoch, v.activationEligibilityEpoch,
            v.effectiveBalance)) =
        some (FAR_FUTURE_EPOCH, 9, 32000000000) ∧
      t.balances.data[0]? = some 31500000000 := by
  refine ⟨_, _, rfl, rfl, rfl⟩

#print axioms booking_unassigns_underfunded

/-- A compounding replaced signer: activation 0, handover epoch 5, no exit, 64 ETH. -/
def bigSigner : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 64000000000, false, 5, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The state `p0` with a compounding replaced signer of 64 ETH effective balance. -/
def p3 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[bigSigner] (fun h => absurd h (by decide))
  balances := ⟨#[64000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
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
  consolidationBalanceToConsume := fun _ => 64000000000
  earliestConsolidationEpoch := fun _ => FAR_FUTURE_EPOCH
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[⟨0, 1000000000, 20⟩], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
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

/-- With a far cursor, the 64 ETH replaced signer goes from an assigned activation to activation
`FAR_FUTURE_EPOCH`. ValidatorStep's pre-key charge of a candidate is `MAX_EFFECTIVE_BALANCE`
(32 ETH on the minimal preset) for an assigned activation, and at least the effective balance
for an unassigned one, so the charge rises from 32 to 64 ETH. That refutes, for this step, that
the registry updates do not raise the pre-key charge at PQ. -/
theorem booking_raises_preKeyCharge :
    ∃ t epoch, PqDeposits.moveToActiveValidator 64000000000 p3 (by decide) 0 64000000000 9 =
        .ok (t, epoch) ∧
      p3.validators.data[0]?.map (·.activationEpoch) = some 0 ∧
      t.validators.data[0]?.map
          (fun (v : Validator) => (v.activationEpoch, v.effectiveBalance)) =
        some (FAR_FUTURE_EPOCH, 64000000000) ∧
      Preset.minimal.MAX_EFFECTIVE_BALANCE = 32000000000 := by
  refine ⟨_, _, rfl, rfl, rfl, rfl⟩

#print axioms booking_raises_preKeyCharge

/-- A slashed replaced signer with no exit: activation 0, handover epoch 5. -/
def slashedSigner : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 32000000000, true, 5, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The state `p0` with the signer slashed and an ordinary cursor. -/
def p4 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[slashedSigner] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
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
  consolidationBalanceToConsume := fun _ => 64000000000
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[⟨0, 1000000000, 20⟩], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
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

/-- A slashed replaced signer with no exit, activated at 0 by epoch 10, is booked to activation
15. So "every slashed validator is activated by the current epoch" does not survive this step on
its own: the refill and the top-up read only a missing exit, not the slashed flag. -/
theorem booking_unactivates_slashed :
    ∃ t epoch, PqDeposits.moveToActiveValidator 64000000000 p4 (by decide) 0 32000000000 9 =
        .ok (t, epoch) ∧
      p4.validators.data[0]?.map (fun (v : Validator) => (v.slashed, v.activationEpoch)) =
        some (true, 0) ∧
      t.validators.data[0]?.map (fun (v : Validator) => (v.slashed, v.activationEpoch)) =
        some (true, 15) ∧
      getCurrentEpoch t = 10 := by
  refine ⟨_, _, rfl, rfl, rfl, rfl⟩

#print axioms booking_unactivates_slashed

end EthLib.Consensus.PqBookingControl
