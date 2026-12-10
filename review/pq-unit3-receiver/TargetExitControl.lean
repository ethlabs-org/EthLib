import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Consensus.Transition.Requests

/-!
# A consolidation target that books its exit at 32 ETH is active at 2048 ETH before it leaves

Arbitrary-state control for the open law R of the receiver row.

R is about a validator that has booked its exit.

It says that the effective balance of that validator stays at most the charge it booked.

One constructed Heze state `h0` at slot 80, epoch 10, on the minimal preset.

It is not a run from genesis.

- Validator 0, the target V: compounding, active, not exiting.
  V has 32 ETH balance and effective balance.
- Validator 1, the source S: 2016 ETH balance and effective balance.
  S has exit epoch 5 and withdrawable epoch 9.
- One pending consolidation moves S to V. The earliest exit epoch is 20.

The rules that the control runs are those of Electra, which Heze keeps:
- `initiateValidatorExit` books the exit of V at its effective balance, 32 ETH.
  It gives exit epoch 21 (`target_books_32`).
- `processPendingConsolidations` reads only the source.
  It moves the consolidation when S's withdrawable epoch is at most the next epoch.
  Here S's withdrawable epoch ≤ the settling epoch < V's exit epoch.
  The values are 9 ≤ 11 < 21 (`source_settles_before_exit`).
- `processEffectiveBalanceUpdates` then raises V to 2048 ETH.
  V is active at epoch 11 (`target_active_at_2048`).

So V is active at 2048 ETH effective balance while its booked charge is 32 ETH.
-/

namespace EthLib.Consensus.TargetExitControl

open Base Uint64 Serialization.Ssz

/-- The target V: compounding, active from genesis, not exiting, with 32 ETH. -/
def target : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The source S: 2016 ETH, exit epoch 5, withdrawable epoch 9. -/
def source : Validator :=
  ⟨⟨Vector.replicate 48 2⟩, Vector.replicate 32 2, 2016000000000, false, 0, 0, 5, 9⟩

/-- A bid with no value, at Heze. -/
def hezeBid : ExecutionPayloadBid Preset.minimal .hegota where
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
  blobKzgCommitments := ⟨#[], by decide⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- The Heze state at slot 80 with V, S and the consolidation of S into V. -/
def h0 : BeaconState Preset.minimal .hegota where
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
  validators := .ofData #[target, source] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 2016000000000], fun h => absurd h (by decide)⟩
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
  currentSyncCommittee := fun _ => .of committee
  nextSyncCommittee := fun _ => .of committee
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 9
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 20
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[⟨1, 0⟩], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => hezeBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], by decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attesterRecords := fun h => absurd h (by decide)

/-- The state after V books its exit, or `h0` if the booking fails.

`booked_ok` shows that the booking does not fail. -/
def booked : BeaconState Preset.minimal .hegota :=
  match initiateValidatorExit Config.minimal h0 0 with
  | .ok state => state
  | .error _ => h0

/-- The booking of V's exit succeeds and gives `booked`. -/
theorem booked_ok : initiateValidatorExit Config.minimal h0 0 = .ok booked := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is `ok`.
  have h : (match initiateValidatorExit Config.minimal h0 0 with
      | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  unfold booked
  revert h
  cases initiateValidatorExit Config.minimal h0 0 <;> simp

#print axioms booked_ok

/-- V books its exit at its effective balance of 32 ETH, and leaves at epoch 21. -/
theorem target_books_32 :
    initiateValidatorExit Config.minimal h0 0 = .ok booked ∧
      h0.validators.data[0]?.map (·.effectiveBalance) = some 32000000000 ∧
      booked.validators.data[0]?.map (·.exitEpoch) = some 21 :=
  ⟨booked_ok, rfl, by decide +kernel⟩

#print axioms target_books_32

/-- After the booking, S's withdrawable epoch ≤ the settling epoch < V's exit epoch: 9 ≤ 11 < 21.
-/
theorem source_settles_before_exit :
    booked.validators.data[1]?.map (·.withdrawableEpoch) = some 9 ∧
      getCurrentEpoch booked + 1 = 11 ∧
      booked.validators.data[0]?.map (·.exitEpoch) = some 21 := by
  decide +kernel

#print axioms source_settles_before_exit

/-- What the control reads of V after the epoch steps.

It reads V's balance, effective balance and exit epoch.

It also reads whether V is active at the settling epoch 11. -/
def readTarget (state : BeaconState Preset.minimal .hegota) :
    Option (Gwei × Gwei × Epoch × Bool) := do
  let validator ← state.validators.data[0]?
  return (← state.balances.data[0]?, validator.effectiveBalance, validator.exitEpoch,
    isActiveValidator validator 11)

/-- After the booking, the consolidation moves 2016 ETH to V.

The update then raises V to 2048 ETH effective balance.

V still has exit epoch 21, and it is active at the settling epoch 11. -/
theorem target_active_at_2048 :
    (processPendingConsolidations booked (by decide) >>= processEffectiveBalanceUpdates).map
        readTarget = .ok (some (2048000000000, 2048000000000, 21, true)) := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processPendingConsolidations booked (by decide) >>=
        processEffectiveBalanceUpdates).map readTarget with
      | .ok x => decide (x = some (2048000000000, 2048000000000, 21, true))
      | .error _ => false) = true := by
    decide +kernel
  revert h
  cases (processPendingConsolidations booked (by decide) >>= processEffectiveBalanceUpdates).map
    readTarget <;> simp

#print axioms target_active_at_2048

end EthLib.Consensus.TargetExitControl
