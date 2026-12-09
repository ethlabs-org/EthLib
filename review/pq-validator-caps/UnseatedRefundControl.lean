import EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# From PQ an unseated entrant is refunded with no activation

Arbitrary-state control for the `f < .pq` premise of `UnassignedEligibleBalance`.

That premise is one of the companions of `CapStep`, and this control uses today's PQ path.

The path is `exitUnseatedEntrants`, then the sweep.

The two constructed PQ states use the minimal preset and config, and neither is a run from genesis.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.

`r0` is at epoch 10.

Validator 0 is a registered entrant with compounding credentials and 32 ETH, never activated.

Validator 1 holds the only seat, with 32 ETH.

The consolidation churn is then at most the activation balance, so no validator takes a seat.

`registry_exits_unseated` runs the registry stage on `r0`.

Validator 0 wins no seat, so it exits at epoch 10, withdrawable at epoch 266, with no activation.

`r2` is that validator at epoch 266, its withdrawable epoch, with the parent block full.

`refund_breaks_unassignedEligibleBalance` shows that `UnassignedEligibleBalance` holds at `r2`.

The sweep then withdraws the whole balance of validator 0, as the spec intends.

So `UnassignedEligibleBalance` fails, and its premise `f < .pq` is forced today.
-/

namespace EthLib.Consensus.UnseatedRefundControl

open Base Uint64 Serialization.Ssz Internal

/-- A registered entrant with compounding credentials and 32 ETH, eligible since epoch 0. -/
def entrant : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 32000000000, false, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The seated validator, with 32 ETH. -/
def holder : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A bid with no value whose block hash is the latest block hash, so the parent is full. -/
def fullBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 9
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A closed PQ state at slot 80, epoch 10: the entrant 0 and the seated validator 1. -/
def r0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[entrant, holder] (fun h => absurd h (by decide))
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
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => fullBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[⟨0, Vector.replicate 64 0⟩, ⟨1, Vector.replicate 64 1⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[⟨1, 0, FAR_FUTURE_EPOCH⟩]⟩

/-- The entrant after `exitUnseatedEntrants` at epoch 10: exit 10, withdrawable `10 + 256`. -/
def exited : Validator := { entrant with exitEpoch := 10, withdrawableEpoch := 266 }

/-- The registry stage at epoch 10 leaves the entrant unseated and exits it, with no activation.

Its effective balance, balance and eligibility stay, and the holder is unchanged. -/
theorem registry_exits_unseated :
    (processRegistryUpdates Config.minimal r0).map (·.validators.data) =
      .ok #[exited, holder] := by
  simp only [processRegistryUpdates]
  decide +kernel

#print axioms registry_exits_unseated

/-- The state of `registry_exits_unseated` at epoch 266, the withdrawable epoch of validator 0. -/
def r2 : BeaconState Preset.minimal .pq :=
  { r0 with
    slot := 2128
    validators := .ofData #[exited, holder] (fun h => absurd h (by decide)) }

/-- Whether the sweep on `r2` succeeds with validator 0 at 0 ETH and the registry unchanged. -/
def swept : Bool :=
  match processWithdrawals r2 (by decide) (fun h => absurd h (by decide)) with
  | .ok t => t.balances.data == #[0, 32000000000] && t.validators.data == #[exited, holder]
  | .error _ => false

/-- The sweep on `r2` succeeds and withdraws the 32 ETH of validator 0. -/
theorem swept_ok : swept = true := by
  simp only [swept, processWithdrawals]
  decide +kernel

/-- `UnassignedEligibleBalance` holds at `r2`, and the sweep of the next block breaks it.

Validator 0 has no activation, and the sweep withdraws its 32 ETH.

Its effective balance of 32 ETH then exceeds its balance of 0. -/
theorem refund_breaks_unassignedEligibleBalance :
    UnassignedEligibleBalance r2 ∧
      ∃ t, processWithdrawals r2 (by decide) (fun h => absurd h (by decide)) = .ok t ∧
        t.balances.data = #[0, 32000000000] ∧ ¬ UnassignedEligibleBalance t := by
  refine ⟨?_, ?_⟩
  · intro i v found far
    match i, found with
    | 0, found =>
      simp only [r2] at found
      cases found
      exact ⟨⟨32000000000, rfl, by decide⟩, fun _ => by decide, rfl⟩
    | 1, found =>
      simp only [r2] at found
      cases found
      exact absurd far (by decide)
    | _ + 2, found => simp [r2] at found
  · have computed := swept_ok
    revert computed
    cases h : processWithdrawals r2 (by decide) (fun h => absurd h (by decide)) with
    | error => simp [swept, h]
    | ok t =>
      intro computed
      simp only [swept, h, Bool.and_eq_true, beq_iff_eq] at computed
      refine ⟨t, rfl, computed.1, fun held => ?_⟩
      obtain ⟨⟨balance, located, low⟩, _, _⟩ := held 0 exited (by rw [computed.2]; rfl) rfl
      rw [computed.1] at located
      cases located
      exact absurd low (by decide)

#print axioms refund_breaks_unassignedEligibleBalance

end EthLib.Consensus.UnseatedRefundControl
