module

public import EthLib.Consensus.Proofs.Transition.Totality.RunHypotheses
public import EthLib.Consensus.Proofs.Transition.FfgSlackActive

/-!
# At the epoch before PQ, the Heze and PQ justifying steps read different sets

Control for the `boundary` premise of the run-indexed FFG cores (workbench#13 r385, r388, r390).

The state `heze` is a constructed Heze state at slot 80, the first slot of epoch 10.

It is on the minimal preset.

It is not a run from genesis.

With `PQ_FORK_EPOCH = 10`, the upgrade to PQ is due there, and epoch 9 is `PQ_FORK_EPOCH - 1`.

Validator 0 registered a PQ key and is at the cap of the draw.

Validator 1 did not register; it is active, does not exit and has an execution address.

The specification keeps such a validator in the reserve (fork.md:42-43).

`upgradeToPq_heze_ok` shows that the upgrade succeeds.

`heze_reads_reserve` shows that the last Heze step reads validator 1 at epoch 9.

`pq_omits_reserve` shows that after any successful upgrade, the PQ state does not read it.

Its records are those of the selected signers only (UpgradePq:82).

So the two justifying steps of the checkpoint of epoch 9 read different sets.

workbench#13/7529897782 and 7530077835 describe the same split.

The Heze step reads its state at slot 79, and the PQ step reads its state at slot 87.

Neither changes who is active at epoch 9, nor adds a record that attests at epoch 9.

That link is argued from the definitions, not checked here.
-/

namespace EthLib.Consensus.FfgBoundaryControl

open Base Uint64 Serialization.Ssz

/-- A registered validator at the cap of the draw, active from epoch 0. -/
def signer : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 2048000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- An unregistered validator, active from epoch 0, with an execution address and no exit. -/
def reserve : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 1, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .hegota where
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

/-- A closed Heze state at slot 80, the first slot of epoch 10, with two active validators.

Only validator 0 registered a PQ key. -/
def heze : BeaconState Preset.minimal .hegota where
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
  validators := .ofData #[signer, reserve] (fun h => absurd h (by decide))
  balances := ⟨#[2048000000000, 32000000000], fun h => absurd h (by decide)⟩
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
  currentSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.minimal)
  nextSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.minimal)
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
  validatorPqRegistrations := fun _ => ⟨#[⟨0, Vector.replicate 64 0⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attesterRecords := fun h => absurd h (by decide)

/-- The minimal config with the PQ fork at epoch 10. -/
def config : Config := { Config.minimal with PQ_FORK_EPOCH := 10 }

/-- The upgrade to PQ is due at `heze`. -/
theorem upgradeDue_heze : upgradeDue config ⟨.hegota, heze⟩ = true := by decide +kernel

/-- Only validator 1 is outside the registered indices. -/
theorem reserve_unregistered : 1 ∉ pqRegisteredIndices heze := by decide +kernel

/-- The last Heze step reads every validator active at epoch 9, so it reads validator 1. -/
theorem heze_reads_reserve : (1 : ValidatorIndex) ∈ getActiveValidatorIndices heze 9 := by
  decide +kernel

/-- After any successful upgrade, the PQ state does not read validator 1 at epoch 9.

It has no attester record, since the upgrade records only registered validators. -/
theorem pq_omits_reserve {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config heze = .ok post) :
    (1 : ValidatorIndex) ∉ getActiveValidatorIndices post 9 := by
  rw [mem_getActiveValidatorIndices_pq (by decide)]
  intro attesting
  obtain ⟨-, -, each⟩ := computeAttesterRecords_spec (upgradeToPq_attesterRecords ok)
  unfold isAttestingValidator getAttesterRecord? at attesting
  cases found : (post.attesterRecords (by decide)).data.find? (·.validatorIndex == 1) with
  | none => simp [found] at attesting
  | some r =>
    have named := Array.find?_some found
    have member := Array.mem_of_find?_eq_some found
    simp only [beq_iff_eq] at named
    obtain ⟨-, -, registered, -⟩ := each r member
    rw [named] at registered
    exact reserve_unregistered registered

/-- The upgrade from `heze` succeeds.

Validator 0 is registered, active and at the cap of the draw, so the proposer draws end. -/
theorem upgradeToPq_heze_ok : ∃ post, upgradeToPq config heze = .ok post := by
  refine upgradeToPq_exists_ok (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) ?_
  intro delay out outOk post validators mixes registrations offset within
  have size := (computeValidators_spec outOk).1
  have capped : ∀ validator ∈ out,
      validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
    intro validator member
    obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
    have hi : i < heze.validators.data.size := size ▸ ho
    rw [(computeValidators_kept outOk i hi ho).2.2.1]
    have caps : ∀ v ∈ heze.validators.data,
        v.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by decide +kernel
    exact caps _ (Array.getElem_mem hi)
  have upgraded := computeValidators_registered outOk (i := 0) (v := signer) rfl
    (by decide +kernel)
  have read : post.validators.data[0]? = some (computeRegisteredValidator heze signer) := by
    rw [validators]; exact upgraded
  have offsetLe : offset ≤ 1 := within
  have registeredMember : (⟨0, Vector.replicate 64 0⟩ : ValidatorPQRegistration) ∈
      (heze.validatorPqRegistrations (by decide)).data := by
    show _ ∈ #[_]
    simp
  refine ⟨by rw [validators, size]; decide, ProposersDrawEnd.of_atCap
    (drawFits_presets .pq).2 (validators ▸ capped)
    ⟨_, Array.mem_of_getElem? read, ?_, fun _ => rfl,
      fun _ => ⟨⟨0, Vector.replicate 64 0⟩, registrations ▸ registeredMember, read⟩, by decide⟩
    (by rw [validators, size]; decide)⟩
  have cases : offset = 0 ∨ offset = 1 := by omega
  rcases cases with rfl | rfl <;> decide +kernel

/-- So the justifying sets of the epoch before PQ differ.

The Heze read has validator 1, and the PQ read after the upgrade does not. -/
theorem boundary_sets_differ {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config heze = .ok post) :
    (getActiveValidatorIndices heze 9).toFinset ≠ (getActiveValidatorIndices post 9).toFinset :=
  fun same => pq_omits_reserve ok
    (List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr heze_reads_reserve))

#print axioms upgradeDue_heze
#print axioms heze_reads_reserve
#print axioms pq_omits_reserve
#print axioms upgradeToPq_heze_ok
#print axioms boundary_sets_differ

end EthLib.Consensus.FfgBoundaryControl
