import EthLib.Consensus.Transition.EpochPending
import EthLib.Consensus.Transition.UpgradePq

/-!
# From PQ two local writes assign an exit to a validator that has none

Arbitrary-state control for the cuts of three theorems from master #5780:

- `advanceSlotAcross_new_validators_unassigned`;
- `Step.new_validators_unassigned_any_fork`, whose slot case it reads;
- `UnassignedKept.upgradeNext`.

The first two say that a step leaves each validator it appends with no activation and no exit.

The third says that an upgrade keeps every unassigned suffix of the registry.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.

- `blsDeposit_exits` tests the PQ deposit applicator, not a whole slot.
  The PQ state `q0` is at epoch 10, with an empty registry and an empty queue.
  The deposit is passed to `applyPendingDepositPq` on its own.
  A deposit with a BLS key and a signature the checks accept creates validator 0.
  It is not registered, so the applicator exits it at once, at epoch 10.
- `upgrade_exits_fresh` tests the per-validator upgrade, not `upgradeNext` or a crossing slot.
  `upgradePqValidator` exits a validator that is neither registered nor active.
  A validator is in that state when the registry appends it.
  Its exit becomes 10.

The pending deposits run in the epoch step of a slot, and the upgrade maps every validator.

So each control separates the local write behind one guard.

Neither is a successful whole step, a run from genesis or a reachability claim.
-/

namespace EthLib.Consensus.NewUnassignedControl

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

/-- A closed PQ state at slot 80, epoch 10, with an empty registry. -/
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

/-- A key outside the XMSS deposit prefix. -/
def blsKey : Cryptography.Bls.BLSPubkey :=
  ⟨Vector.ofFn fun i : Fin 48 => if i.val = 0 then 1 else 7⟩

/-- A 32 ETH deposit with compounding credentials to the BLS key. -/
def blsDeposit : PendingDeposit :=
  ⟨blsKey, Vector.replicate 32 2, 32000000000, Vector.replicate 96 0, 0⟩

/-- What the control reads of the state after the deposit.

The registry holds one validator, at index 0, with the deposit's key.

Its activation is `FAR_FUTURE_EPOCH` and its exit is 10. -/
def exitedAtOnce (result : Except TransitionError (BeaconState Preset.minimal .pq)) : Bool :=
  match result with
  | .ok after =>
    after.validators.data.size == 1 &&
      (after.validators.data[0]?.any fun v =>
        v.pubkey == blsKey && v.activationEpoch == FAR_FUTURE_EPOCH && v.exitEpoch == 10)
  | .error _ => false

/-- The deposit appends validator 0 with an assigned exit. -/
theorem blsDeposit_exits :
    exitedAtOnce
      (applyPendingDepositPq Config.minimal SignatureChecks.acceptAll q0 (by decide) blsDeposit) =
      true := by
  decide +kernel

#print axioms blsDeposit_exits

/-- A validator that is neither active nor exiting, as one is when the registry appends it. -/
def fresh : Validator :=
  ⟨⟨Vector.replicate 48 3⟩, Vector.replicate 32 2, 32000000000, false, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The PQ upgrade at epoch 10 exits the fresh validator when it is not registered. -/
theorem upgrade_exits_fresh :
    upgradePqValidator 10 0 4 false fresh =
      .ok { fresh with exitEpoch := 10, withdrawableEpoch := 14 } :=
  rfl

#print axioms upgrade_exits_fresh

end EthLib.Consensus.NewUnassignedControl
