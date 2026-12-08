module

public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCharge

/-!
# A chain of two pending consolidations raises the potential of the charge

Arbitrary-state control for the credit of `ChargeStep.processPendingConsolidations`.

One constructed PQ state `c0` at epoch 10, on the minimal preset, with the window through epoch 15.

It is not a run from genesis; its state fields are those of `review/pq-unit3-requests`.

Validator 0, `S`, is a source that may withdraw at epoch 9, with 32 ETH.

Validator 1, `T`, is active with an exit at epoch 12, in the window, and 32 ETH.

Validator 2, `U`, is active with no exit, and 32 ETH.

The queue holds A, `S → T`, then B, `T → U`: B was booked while A was pending.

`chain_raises` shows that the pass reads A only, and moves 32 ETH from `S` to `T`.

It frees the 32 ETH lift of `S`.

But `T` gains 32 ETH of excess in the window, and its lift in B rises from 32 to 64 ETH.

So the window and the lifts rise by 32 ETH, and the pass is not a charge step without a credit.

`chain_credit` shows that the credit of the theorem for the one entry read is those 32 ETH.
-/

namespace EthLib.Consensus.ChainCreditControl

open Base Uint64 Serialization.Ssz

/-- A source that may withdraw at epoch 9: activation 0, exit 5, withdrawable 9. -/
def source : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 0, 32000000000, false, 0, 0, 5, 9⟩

/-- The target of A and source of B: active, with an exit at epoch 12, in the window. -/
def middle : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 0, 32000000000, false, 0, 0, 12, 20⟩

/-- The target of B: active, with no exit. -/
def last : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 0, 32000000000, false, 0, 0,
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

/-- A closed PQ state at slot 80, epoch 10, with the chain `0 → 1`, then `1 → 2`. -/
def c0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[source, middle, last] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 32000000000, 32000000000], fun h => absurd h (by decide)⟩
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
  pendingConsolidations := fun _ => ⟨#[⟨0, 1⟩, ⟨1, 2⟩], fun h => absurd h (by decide)⟩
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

/-- The pass reads A only, and the window and the lifts rise by the 32 ETH it moves.

So the pass is not a charge step with no credit, here at the kept budget `2^57`. -/
theorem chain_raises :
    ∃ t, processPendingConsolidations c0 (by decide) = .ok t ∧
      windowStake c0 10 15 + liftsLeft c0 15 = 96000000000 ∧
      windowStake t 10 15 + liftsLeft t 15 = 128000000000 ∧
      ¬ ChargeStep Config.minimal (2 ^ 57) 15 c0 t 0 0 := by
  refine ⟨_, rfl, by decide, by decide, ?_⟩
  unfold ChargeStep chargePotential
  decide

#print axioms chain_raises

/-- The pass reads one entry, and the credit of the theorem for it is the 32 ETH it moves.

With that credit the pass is a charge step, which the theorem gives. -/
theorem chain_credit :
    chainCredit c0 1 (c0.pendingConsolidations (by decide)).data.toList = 32000000000 := by
  decide

#print axioms chain_credit

end EthLib.Consensus.ChainCreditControl
