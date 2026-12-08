import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits

/-!
# Controls: the stake that has not exited can rise without inflow

Constructed minimal-preset PQ states at slot 80, epoch 10, with `PQ_FORK_EPOCH := 9`.
They are constructed states, not runs reached from genesis. The file has no `module` header, so
the kernel reads the bodies it evaluates.

`unexitedStake s 10` is the effective balance of the validators whose exit epoch is after 10.
In both controls the sum of the balances and the queue of pending deposits do not rise, so no
deposit and no issuance pays for the rise of that stake.

(a) A consolidation re-adds exited stake. Validator 1 exited at epoch 9 and is withdrawable at 10;
its pending consolidation into the active compounding validator 2 moves its 32 ETH there. After the
update of the effective balances, the unexited stake rises from 96 ETH to 128 ETH.

(b) Hysteresis. Validator 2 holds 33.25 ETH against an effective balance of 32 ETH, at the edge of
the upward band. One Gwei credited moves its effective balance to 33 ETH: the unexited stake rises
by one ETH for a reward of one Gwei.
-/

namespace EthLib.Consensus.PqUnexitedRiseControls

open Base

def controlConfig : Config := { Config.minimal with PQ_FORK_EPOCH := 9 }

/-- A compounding validator, unslashed, active from epoch 0, with an exit and a withdrawal. -/
def record (tag : UInt8) (effective : Gwei) (exit withdrawable : Epoch) : Validator :=
  ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, effective, false, 0, 0, exit, withdrawable⟩

def emptyBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := Vector.replicate 32 0
  parentBlockRoot := Vector.replicate 32 0
  blockHash := Vector.replicate 32 0
  prevRandao := Vector.replicate 32 0
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A state at slot 80 with four validators, their balances and the pending consolidations. -/
def controlState (validators : Array Validator) (vsized : validators.size = 4)
    (balances : Array Gwei) (sized : balances.size = 4)
    (consolidations : Array PendingConsolidation) (csized : consolidations.size ≤ 1) :
    BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨79, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData validators (fun _ => by rw [vsized]; decide)
  balances := ⟨balances, fun _ => by rw [sized]; decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0, 0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun h => absurd h.2 (by decide)
  nextSyncCommittee := fun h => absurd h.2 (by decide)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 0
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
  pendingConsolidations := fun _ => ⟨consolidations, fun _ =>
    Nat.le_trans csized (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => emptyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩

/-! ## (a) A consolidation re-adds exited stake -/

/-- Validator 1 exited at 9, withdrawable at 10, and consolidates into the active validator 2. -/
def consolidating : BeaconState Preset.minimal .pq :=
  controlState
    #[record 1 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH, record 2 32000000000 9 10,
      record 3 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 4 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH] rfl
    #[32000000000, 32000000000, 32000000000, 32000000000] rfl #[⟨1, 2⟩] (by decide)

/-- Constructed state: the consolidations, then the update of the effective balances, raise the
unexited stake at epoch 10 from 96 to 128 ETH. The balances stay at 128 ETH and no deposit is
pending, so neither deposits nor issuance pay for the rise. -/
theorem consolidation_reAdds :
    unexitedStake consolidating 10 = 96000000000 ∧
      balanceSum consolidating = 128000000000 ∧
      (do
        let t ← processPendingConsolidations consolidating (by decide)
        processEffectiveBalanceUpdates t).map
          (fun u => (unexitedStake u 10, balanceSum u, pendingDepositSum u)) =
        .ok (128000000000, 128000000000, 0) := by
  decide +kernel

/-! ## (b) Hysteresis -/

/-- Validator 2 holds 33.25 ETH against an effective balance of 32 ETH. -/
def banded (extra : Gwei) : BeaconState Preset.minimal .pq :=
  controlState
    #[record 1 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 2 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 3 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 4 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH] rfl
    #[32000000000, 33250000000 + extra, 32000000000, 32000000000] rfl #[] (by decide)

/-- Constructed states: without a credit the update keeps the unexited stake at 128 ETH. With a
credit of one Gwei it rises to 129 ETH: one ETH of stake for one Gwei of reward. -/
theorem hysteresis_step :
    (processEffectiveBalanceUpdates (banded 0)).map (unexitedStake · 10) = .ok 128000000000 ∧
      balanceSum (banded 1) = balanceSum (banded 0) + 1 ∧
      (processEffectiveBalanceUpdates (banded 1)).map (unexitedStake · 10) =
        .ok 129000000000 := by
  decide +kernel

end EthLib.Consensus.PqUnexitedRiseControls
