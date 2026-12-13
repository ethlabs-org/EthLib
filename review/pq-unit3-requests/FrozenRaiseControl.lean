module

public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.Totality.Consolidations

/-!
# From PQ the pending consolidations can fail on the frozen raise

Arbitrary-state control for `processPendingConsolidations_total`.

One constructed PQ state `q0` at epoch 10, on the minimal preset.

It is not a run from genesis.

Validator 0 is a source that may withdraw at epoch 9, with a balance of 1 ETH.

Validator 1 is an active target without a seat whose effective balance is `2^64 - 1`.

One consolidation moves validator 0 to validator 1.

`frozen_raise_overflows` takes the premises of `processPendingConsolidations_total`.

It shows that `q0` meets every one of them.

The premises are one balance per validator and a balance sum below `2^64`.

They also require both indices inside the registry, and a next epoch that fits.

It also shows that the step fails.

The frozen raise of spec 42111688b adds the moved amount to the target's effective balance.

It adds it with a checked sum, which overflows.

`frozen_raise_room` runs the same step with the target's effective balance at 32 ETH.

That step succeeds.

`frozen_raise_changes_registry` shows that this step raises the target's effective balance.

It raises it from 32 to 33 ETH, so the pass does not keep the registry from PQ.
-/

namespace EthLib.Consensus.FrozenRaiseControl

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

/-- `q0` meets the premises of `processPendingConsolidations_total`, and the step fails. -/
theorem frozen_raise_overflows :
    BalancesMatch q0 ∧ balanceSum q0 < 2 ^ 64 ∧
      (∀ consolidation ∈ (q0.pendingConsolidations (by decide)).data,
        consolidation.sourceIndex.toNat < q0.validators.data.size ∧
          consolidation.targetIndex.toNat < q0.validators.data.size) ∧
      (getCurrentEpoch q0).toNat + 1 < 2 ^ 64 ∧
      ∃ error, processPendingConsolidations q0 (by decide) = .error error := by
  refine ⟨rfl, by decide, ?_, by decide, ⟨_, rfl⟩⟩
  intro consolidation member
  simp only [q0, List.mem_toArray, List.mem_singleton] at member
  subst member
  decide

#print axioms frozen_raise_overflows

/-- The same target with an effective balance of 32 ETH. -/
def smallTarget : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- `q0` with the target's effective balance at 32 ETH. -/
def q1 : BeaconState Preset.minimal .pq :=
  { q0 with validators := .ofData #[source, smallTarget] (fun h => absurd h (by decide)) }

/-- With room for the raise, the same step succeeds: the failure of `q0` is the raise. -/
theorem frozen_raise_room :
    ∃ after, processPendingConsolidations q1 (by decide) = .ok after :=
  ⟨_, rfl⟩

#print axioms frozen_raise_room

/-- From PQ the pass changes the registry: the unseated target of `q1` rises from 32 to 33 ETH.

That refutes the registry equality of `processPendingConsolidations_fields` from PQ.

From PQ it also refutes that of `processPendingConsolidations_kept` before its restatement. -/
theorem frozen_raise_changes_registry :
    ∃ after, processPendingConsolidations q1 (by decide) = .ok after ∧
      q1.validators.data[1]?.map (·.effectiveBalance) = some 32000000000 ∧
      after.validators.data[1]?.map (·.effectiveBalance) = some 33000000000 :=
  ⟨_, rfl, rfl, rfl⟩

#print axioms frozen_raise_changes_registry

/-- From PQ the pass raises the sum of the effective balances: on `q1` it rises by 1 ETH.

That refutes the equality of `processPendingConsolidations_effectiveSupply_eq` from PQ. -/
theorem frozen_raise_effectiveSupply :
    ∃ after, processPendingConsolidations q1 (by decide) = .ok after ∧
      effectiveBalanceSum q1 = 33000000000 ∧ effectiveBalanceSum after = 34000000000 :=
  ⟨_, rfl, rfl, rfl⟩

#print axioms frozen_raise_effectiveSupply

/-- On `q1` the pass moves 1 ETH, and the sum of the effective balances rises by exactly that:
`passPendingConsolidations_effectiveBalanceSum_le` is attained. -/
theorem frozen_raise_moved :
    passMoved (getCurrentEpoch q1 + 1) q1 (q1.pendingConsolidations (by decide)).data.toList =
      .ok 1000000000 :=
  rfl

#print axioms frozen_raise_moved

end EthLib.Consensus.FrozenRaiseControl
