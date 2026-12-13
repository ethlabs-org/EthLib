import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Transition.UpgradeMerge

/-!
# The PQ merge can retarget a pending consolidation onto its own source

Arbitrary-state control for `PendingApart` across `mergeConsolidationRegistrations`.

That merge is fork.md :145–206 at fa80959a1, the first step of `upgradeToPq`.

The state `heze` is a constructed minimal Heze state at slot 80, not a run from genesis.

Its two validators have compounding credentials that name one address:

- validator 0, `pendingSource`, is the source of the pending consolidation `(0, 1)`.
  So it has an exit (epoch 20).
  It also holds a key registration.
- validator 1, `pendingTarget`, is the target of that consolidation.
  Its registration is a consolidation entry that names the key of validator 0.

The merge consolidates 1 into 0, so `target_of[1] = 0`.

It moves the pending consolidation `(0, 1)` to the target of 1: it becomes `(0, 0)`.

- `merge_self`: the merged queue is exactly `[(0, 0)]`, so `PendingApart` fails after the merge.
- `not_eligible`: `heze` breaks `RegisteredValidatorsEligible`.
  The reason is that validator 0 is registered with an exit.

So the (x, x) entry needs a registered validator with an exit.

On a reached run, `RegisteredValidatorsEligible` holds and every pending source has an exit.

So on a reached run no pending source is a merge target, and the retarget cannot produce (x, x).

That reached-run side is a proof obligation of the port, not part of this control.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.MergeSelfControl

open Base Uint64 Serialization.Ssz

/-- Compounding credentials that name the address `10…10`. -/
def credentials : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then 2 else if i.val < 12 then 0 else 10

/-- The source of the pending consolidation: active, with an exit at epoch 20. -/
def pendingSource : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, credentials, 32000000000, false, 0, 0, 20, 276⟩

/-- The target of the pending consolidation: active, with no exit. -/
def pendingTarget : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, credentials, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The key registration of validator 0. -/
def keyData : Vector UInt8 64 := Vector.replicate 64 3

/-- Consolidation PQ data that names the key of validator 0. -/
def consolidationData : Vector UInt8 64 :=
  Vector.ofFn fun i : Fin 64 => if i.val < 16 then 0 else 9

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
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A closed Heze state at slot 80 with the pending consolidation `(0, 1)`. -/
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
  validators := .ofData #[pendingSource, pendingTarget] (fun h => absurd h (by decide))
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
  earliestExitEpoch := fun _ => 20
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 20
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
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[⟨0, keyData⟩, ⟨1, consolidationData⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The merge moves the pending consolidation `(0, 1)` to `(0, 0)`. -/
theorem merge_self :
    (mergeConsolidationRegistrations heze).map
        (fun merged => (merged.pendingConsolidations (by decide)).data) =
      .ok #[⟨0, 0⟩] := by
  decide +kernel

#print axioms merge_self

/-- `heze` breaks `RegisteredValidatorsEligible`: validator 0 is registered with an exit. -/
theorem not_eligible : ¬ RegisteredValidatorsEligible heze (by decide) := by
  intro eligible
  obtain ⟨v, found, stays, -⟩ := eligible ⟨0, keyData⟩ (by decide +kernel)
  have : v = pendingSource := by
    simpa [heze] using found.symm
  subst this
  exact absurd stays (by decide)

#print axioms not_eligible

end EthLib.Consensus.MergeSelfControl
