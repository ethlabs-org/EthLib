module

public import EthLib.Consensus.Proofs.Transition.ActiveTotal
import EthLib.Base.Proofs.Toolchain.ListControl

/-!
# Without unique records, the prune of the registry updates changes who attests

Control for the premise `RecordsKept` of `EpochTrace.totalActive_eq_of_pq`, on a constructed state.

It separates that premise at the prune step only.

It does not run the scheduled prefix of the epoch, and it does not compute either total.

The state is group 1's `q1`, at epoch 10 on the minimal preset, and it is not a run from genesis.

Validator 1 is active with an effective balance of 32 ETH, and it has two attester records.

Its first record ended at epoch 9, and its second covers epoch 10, so it does not attest now.

`prune_q2` runs the prune, the first step of the registry updates, which drops the first record.

`prune_adds_attester` shows that validator 1 then joins the active indices with its 32 ETH.

No other validator attests, so by inspection the total goes from the floor of 1 ETH to 32 ETH.

`duplicate_not_unique` shows that the records of the state are not unique.
-/

namespace EthLib.Consensus.ActiveTotalControl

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

/-- `q1` with two records for validator 1: one that ended at epoch 9, one that covers epoch 10. -/
def q2 : BeaconState Preset.minimal .pq :=
  { q1 with attesterRecords := fun _ => ⟨#[⟨1, 0, 9⟩, ⟨1, 0, FAR_FUTURE_EPOCH⟩]⟩ }

/-- `q2` after the prune: only the record that covers epoch 10 is left. -/
def pruned : BeaconState Preset.minimal .pq :=
  { q2 with attesterRecords := fun _ => ⟨#[⟨1, 0, FAR_FUTURE_EPOCH⟩]⟩ }

/-- The prune of the registry updates drops the first record of validator 1. -/
theorem prune_q2 : pruneAttesterRecords q2 (by decide) = .ok pruned := by
  have records : (q2.attesterRecords (by decide)).data =
      [⟨1, 0, 9⟩, ⟨1, 0, FAR_FUTURE_EPOCH⟩].toArray := rfl
  have previous : getPreviousEpoch q2 = 9 := rfl
  have read : getValidator q2 1 = .ok smallTarget := rfl
  have far : (9 : Epoch) < smallTarget.exitEpoch := by decide
  simp only [pruneAttesterRecords, records, previous, List.filterM_toArray,
    Toolchain.List.filterM_eq, Toolchain.List.filterAuxM_cons, Toolchain.List.filterAuxM_nil,
    read, far, bind, Except.bind, pure, Except.pure]
  rfl

#print axioms prune_q2

/-- Before the prune, validator 1 of `q2` is not among the active indices of epoch 10.

After it, validator 1 is among them, with its 32 ETH. -/
theorem prune_adds_attester :
    (1 : ValidatorIndex) ∉ getActiveValidatorIndices q2 (getCurrentEpoch q2) ∧
      (1 : ValidatorIndex) ∈ getActiveValidatorIndices pruned (getCurrentEpoch q2) ∧
      pruned.validators.data[1]?.map (·.effectiveBalance) = some 32000000000 := by
  rw [mem_getActiveValidatorIndices_pq (by decide), mem_getActiveValidatorIndices_pq (by decide)]
  exact ⟨by decide, rfl, rfl⟩

#print axioms prune_adds_attester

/-- The records of `q2` name validator 1 twice. -/
theorem duplicate_not_unique : ¬ q2.AttesterRecordsUnique :=
  fun unique => absurd (unique (by decide)) (by decide)

#print axioms duplicate_not_unique

end EthLib.Consensus.ActiveTotalControl
