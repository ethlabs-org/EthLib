import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve

/-!
# From PQ a validator seated from the reserve raises the total without a gain term

Arbitrary-state control for the `seating` term of `quorumReserve`.

The states start from a copy of L6's `HysteresisControl.base` template, minimal preset.

They are not reached by a run from genesis.

`seated` is at epoch 10, with one compounding validator active from epoch 0.

Its effective balance is its cap, 2048 ETH, and its only record activates at epoch 11.

`seatedNext` is the same state at epoch 11.

The attesting total rises from the 1 ETH floor to 2048 ETH.

The validator does not join the active set, and it has no headroom below its cap.

So the gain of the reserve, `joining + min headroom (…)`, is 0 for it.

The proposed `seating` term counts its 2048 ETH.
-/

namespace EthLib.Consensus.SeatingControl

open Base Uint64 Serialization.Ssz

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

/-- A closed PQ state at slot 80, epoch 10.

It is a template: `reserve` and `exiting` replace its registry. -/
def base : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[] (fun h => absurd h (by decide))
  balances := ⟨#[], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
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
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[]⟩


/-- An active compounding validator at its cap, 2048 ETH. -/
def entrant : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 2048000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- Epoch 10, with the entrant's record activating at epoch 11. -/
def seated : BeaconState Preset.minimal .pq :=
  { base with
    validators := .ofData #[entrant] (fun h => absurd h (by decide))
    balances := ⟨#[2048000000000], fun h => absurd h (by decide)⟩
    previousEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
    currentEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
    inactivityScores := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
    attesterRecords := fun _ => ⟨#[⟨0, 11, FAR_FUTURE_EPOCH⟩]⟩ }

/-- The same state at epoch 11. -/
def seatedNext : BeaconState Preset.minimal .pq := { seated with slot := 88 }

/-- At epoch 10 no record attests, so the total is the floor of one increment. -/
theorem total_before :
    getTotalActiveBalance seated = .ok Preset.minimal.EFFECTIVE_BALANCE_INCREMENT := by
  decide +kernel

#print axioms total_before

/-- At epoch 11 the entrant attests, and the total is its 2048 ETH. -/
theorem total_after : getTotalActiveBalance seatedNext = .ok 2048000000000 := by
  decide +kernel

#print axioms total_after

/-- The entrant is active at epoch 10, so it does not join the active set. -/
theorem joining_zero : Models.Network.joiningStake seated = 0 := by
  decide +kernel

#print axioms joining_zero

/-- The entrant is active at both epochs and at its cap, so the reserve's headroom is 0. -/
theorem at_cap :
    isActiveAt seated (getCurrentEpoch seated) 0 = true ∧
      isActiveAt seated (getCurrentEpoch seated + 1) 0 = true ∧
      entrant.effectiveBalance = Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA ∧
      withdrawalMaxEffectiveBalance Preset.minimal .pq entrant =
        Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  decide +kernel

#print axioms at_cap

/-- The proposed `seating` term counts the entrant's effective balance. -/
theorem seating_counts :
    (∑ i ∈ (Finset.range seated.validators.data.size).filter fun i =>
        isActiveAt seated (getCurrentEpoch seated) i = true ∧
          (getAttesterRecord? seated (by decide) (UInt64.ofNat i)).any
            (·.attesterActivationEpoch == getCurrentEpoch seated + 1) = true,
      ((seated.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) =
      2048000000000 := by
  decide +kernel

#print axioms seating_counts

end EthLib.Consensus.SeatingControl
