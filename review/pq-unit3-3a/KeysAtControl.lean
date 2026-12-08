module

public import EthLib.Consensus.Proofs.DirectSafety.ChurnBounds

/-!
# From PQ, an active validator with no attester record has no key of the epoch

Control for the PQ form of `mem_keysAt_epoch_of_indexable` (DirectSafety/ChurnBounds).

The unit-2 form read the right side by `isActiveValidatorAtFork`, which is activity by the epochs.

From PQ the active indices are the attesting set, read from the attester records.

The state `r0` is the closed PQ state of ActiveTotalControl, at epoch 10 on the minimal preset.

Its validator 1 has 32 ETH and no attester record.

It is an arbitrary state, not a run from genesis.

`old_form_false` shows that the unit-2 iff fails on `r0` for the key of validator 1.

That validator is active by its epochs, and its key is not a key of the epoch.

`new_form_holds` reads the same key through the PQ form, whose right side is `isAttestingAtFork`.
-/

namespace EthLib.Consensus.KeysAtControl

open Base Uint64 Serialization.Ssz

/-- A validator that may withdraw at epoch 9: activation 0, exit 5, withdrawable 9. -/
def source : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 1000000000, false, 0, 0, 5, 9⟩

/-- A validator active from epoch 0, never exiting, at 32 ETH. -/
def member : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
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

/-- A closed PQ state at slot 80, epoch 10, with no attester record. -/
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
  validators := .ofData #[source, member] (fun h => absurd h (by decide))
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

/-- With no attester record, no index is active at epoch 10. -/
theorem no_active_index : getActiveValidatorIndices r0 (getCurrentEpoch r0) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun index active => ?_
  rw [mem_getActiveValidatorIndices_pq (by decide)] at active
  have none : getAttesterRecord? r0 (by decide) index = none := rfl
  simp [isAttestingValidator, none] at active

#print axioms no_active_index

/-- The unit-2 form of `mem_keysAt_epoch_of_indexable` fails on `r0`. -/
theorem old_form_false :
    ¬ ∀ key, key ∈ DirectSafety.keysAt r0 (getActiveValidatorIndices r0 (getCurrentEpoch r0)) ↔
      ∃ (i : Nat) (v : Validator), r0.validators.data[i]? = some v ∧ v.pubkey = key ∧
        isActiveValidatorAtFork .pq v (getCurrentEpoch r0) = true := by
  intro iff
  have present := (iff member.pubkey).mpr ⟨1, member, rfl, rfl, by decide⟩
  rw [no_active_index] at present
  simp [DirectSafety.keysAt] at present

#print axioms old_form_false

/-- The PQ form reads the same key through `isAttestingAtFork`, which is false for it. -/
theorem new_form_holds :
    member.pubkey ∉ DirectSafety.keysAt r0 (getActiveValidatorIndices r0 (getCurrentEpoch r0)) ∧
      isAttestingAtFork r0 (1 : Nat).toUInt64 member (getCurrentEpoch r0) = false := by
  rw [no_active_index]
  exact ⟨by simp [DirectSafety.keysAt], by decide⟩

#print axioms new_form_holds

end EthLib.Consensus.KeysAtControl
