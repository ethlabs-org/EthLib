module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Transition.EpochUpdates
public import EthLib.Consensus.Transition.PqDeposits
import EthLib.Base.Proofs.Toolchain.ListControl

/-!
# From PQ the registry updates read every unexpired attester record, and seats book balances

Arbitrary-state controls for `processRegistryUpdates_total_of_pq`, on the minimal preset and
config. The states are constructed; they are not runs from genesis.

`r0` is a PQ state at epoch 10 with one active validator, and one attester record that names
index 5, outside the registry, with no exit. `prune_reads_named` shows that `r0` meets the
registry and supply premises of `processRegistryUpdates_total_of_pq`, and that the
step fails: from PQ it first prunes the attester records, and the prune reads the validator of
every record that has not expired. `prune_room` runs the same prune on `r1`, which is `r0`
without the record, and it succeeds. So the step needs each unexpired record to name a
validator of the registry: premise (a), `named`.

`seat_bid_exceeds_effective` shows the bid of premise (b). A compounding validator with an
effective balance of 32 ETH and a balance of 64 ETH bids 64 ETH for a seat
(`getSeatEffectiveBalance`), which is more than its effective balance. So a headroom read from
the effective balances alone does not cover the bookings of the seat updates. That state is
reachable between two effective-balance updates, but this control does not build a run.
-/

namespace EthLib.Consensus.RegistryPqControl

open Base Uint64 Serialization.Ssz

/-- An active validator with compounding credentials and 32 ETH. -/
def holder : Validator :=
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

/-- A closed PQ state at slot 80, epoch 10, with one active validator and one attester record
that names index 5, outside the registry. -/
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
  validators := .ofData #[holder] (fun h => absurd h (by decide))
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
  attesterRecords := fun _ => ⟨#[⟨5, 0, FAR_FUTURE_EPOCH⟩]⟩

/-- The prune of `r0` fails: it reads validator 5. -/
theorem prune_fails : ∃ error, pruneAttesterRecords r0 (by decide) = .error error := by
  simp [pruneAttesterRecords, r0, Toolchain.List.filterM_eq,
    Toolchain.List.filterAuxM_cons, getPreviousEpoch,
    getCurrentEpoch, computeEpochAtSlot, getValidator, holder, bind, Except.bind, pure,
    Except.pure, (by decide :
      ¬FAR_FUTURE_EPOCH ≤ saturatingSub (80 / Preset.minimal.SLOTS_PER_EPOCH) 1),
    Functor.map, Except.map]

#print axioms prune_fails

/-- `r0` meets the registry and supply premises, and the step fails on the record. -/
theorem prune_reads_named :
    r0.RegistryWithinLimit ∧
      3 * (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum r0) < 2 ^ 64 ∧
      (∃ r ∈ (r0.attesterRecords (by decide)).data,
        r0.validators.data.size ≤ r.validatorIndex.toNat) ∧
      ∃ error, processRegistryUpdates Config.minimal r0 = .error error := by
  refine ⟨by unfold BeaconState.RegistryWithinLimit; decide, by decide,
    ⟨⟨5, 0, FAR_FUTURE_EPOCH⟩, by simp [r0], by decide⟩, ?_⟩
  obtain ⟨e, pruned⟩ := prune_fails
  exact ⟨.accessor e, by simp [processRegistryUpdates, pruned, liftAccessor, Except.mapError,
    bind, Except.bind]⟩

#print axioms prune_reads_named

/-- `r0` without the record. -/
def r1 : BeaconState Preset.minimal .pq :=
  { r0 with attesterRecords := fun _ => ⟨#[]⟩ }

/-- Without the record the prune succeeds: the failure of `r0` is the record. -/
theorem prune_room : ∃ after, pruneAttesterRecords r1 (by decide) = .ok after := by
  simp [pruneAttesterRecords, r1, Toolchain.List.filterM_eq,
    Toolchain.List.filterAuxM_nil, bind, Except.bind, pure, Except.pure]

#print axioms prune_room

/-- `r1` with a balance of 64 ETH. -/
def r2 : BeaconState Preset.minimal .pq :=
  { r1 with balances := ⟨#[64000000000], fun h => absurd h (by decide)⟩ }

/-- A seat books 64 ETH for a validator whose effective balance is 32 ETH. -/
theorem seat_bid_exceeds_effective :
    r2.validators.data[0]?.map (·.effectiveBalance) = some 32000000000 ∧
      getSeatEffectiveBalance r2 0 = .ok 64000000000 :=
  ⟨rfl, rfl⟩

#print axioms seat_bid_exceeds_effective

end EthLib.Consensus.RegistryPqControl
