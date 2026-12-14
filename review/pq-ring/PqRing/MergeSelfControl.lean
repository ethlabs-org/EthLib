import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Transition.UpgradeMerge

/-!
# The PQ merge can retarget a pending consolidation onto its own source

This is the arbitrary-state control for `PendingApart` across `mergeConsolidationRegistrations`.

It is ported to the current library for pq-orbit-swarm task 352.

That merge is `merge_consolidation_registrations` (fork.md :188–212 at 3d396fa7a).

`upgradeToPq` runs it on the Heze state before it upgrades the merged state.

The state `heze` is a constructed minimal Heze state at slot 80, not a run from genesis.

Its two validators have compounding credentials that name one address:

- validator 0, `pendingSource`, is the source of the pending consolidation `(0, 1)`.
  So it has an exit (epoch 20).
  It also holds a key registration.
- validator 1, `pendingTarget`, is the target of that consolidation.
  Its registration is a consolidation entry that names the key of validator 0.

The merge consolidates 1 into 0, so `target_of[1] = 0`.

It moves the pending consolidation `(0, 1)` to the target of 1: it becomes `(0, 0)`.

- `apart_before`: `heze` keeps its pending consolidation apart, and its source has an exit.
- `merge_self`: the merged queue is exactly `[(0, 0)]`, so `PendingApart` fails after the merge.
- `not_eligible`: `heze` breaks `RegisteredValidatorsEligible`.
  The reason is that validator 0 is registered with an exit.

So the (x, x) entry needs a registered validator with an exit.

On a reached run, `RegisteredValidatorsEligible` holds and every pending source has an exit.

So on a reached run no pending source is a merge target, and the retarget cannot produce (x, x).

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.MergeSelfControl

open Base Uint64 Serialization.Ssz

/-- Compounding credentials that name the address `10…10`. -/
def credentials : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then 2 else if i.val < 12 then 0 else 10

/-- The source of the pending consolidation: active, with an exit at epoch 20. -/
def pendingSource : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, credentials, 32000000000, false, 0, 0, 20, 276,
    Validator.zeroKey, Validator.zeroKey⟩

/-- The target of the pending consolidation: active, with no exit. -/
def pendingTarget : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, credentials, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- The key registration of validator 0: its first byte is not zero, so it is no consolidation. -/
def keyData : Vector UInt8 72 := Vector.replicate 72 3

/-- Consolidation PQ data: the zero prefix of 24 bytes, then the BLS key of validator 0. -/
def consolidationData : Vector UInt8 72 :=
  Vector.ofFn fun i : Fin 72 => if i.val < 24 then 0 else 9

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

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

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
  currentSyncCommittee := fun _ => .of committee
  nextSyncCommittee := fun _ => .of committee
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
  -- Both registrations were written at slot 0, the finalized slot, so the upgrade keeps them.
  validatorPqRegistrations := fun _ => ⟨#[⟨0, keyData, 0⟩, ⟨1, consolidationData, 0⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The pending consolidations of `heze`. -/
theorem queue_heze : (heze.pendingConsolidations (by decide)).data.toList = [⟨0, 1⟩] := rfl

/-- `heze` keeps its pending consolidation apart, and the source of that consolidation has an exit.

So `PendingApart` holds before the merge, and every pending source has an exit. -/
theorem apart_before :
    PendingApart heze ∧ heze.validators.data[0]? = some pendingSource ∧
      pendingSource.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  refine ⟨fun electra c member => ?_, rfl, by decide⟩
  rw [queue_heze, List.mem_singleton] at member
  subst member
  exact ⟨by decide, by decide⟩

#print axioms apart_before

/-- The state after the merge, or `heze` if the merge fails.

`merged_ok` shows that it does not fail. -/
def merged : BeaconState Preset.minimal .hegota :=
  match mergeConsolidationRegistrations heze with
  | .ok state => state
  | .error _ => heze

/-- The merge of `heze` succeeds and gives `merged`. -/
theorem merged_ok : mergeConsolidationRegistrations heze = .ok merged := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is `ok`.
  have h : (match mergeConsolidationRegistrations heze with
      | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  unfold merged
  revert h
  cases mergeConsolidationRegistrations heze <;> simp

/-- The merge moves the pending consolidation `(0, 1)` to `(0, 0)`, so it breaks `PendingApart`. -/
theorem merge_self :
    mergeConsolidationRegistrations heze = .ok merged ∧
      (merged.pendingConsolidations (by decide)).data = #[⟨0, 0⟩] ∧ ¬ PendingApart merged := by
  have queue : (merged.pendingConsolidations (by decide)).data = #[⟨0, 0⟩] := by
    decide +kernel
  refine ⟨merged_ok, queue, fun apart => ?_⟩
  have member : (⟨0, 0⟩ : PendingConsolidation) ∈
      (merged.pendingConsolidations (by decide)).data.toList := by
    rw [queue]
    simp
  exact (apart (by decide) _ member).1 rfl

#print axioms merge_self

/-- `heze` breaks `RegisteredValidatorsEligible`: validator 0 is registered with an exit. -/
theorem not_eligible : ¬ RegisteredValidatorsEligible heze (by decide) := by
  intro eligible
  obtain ⟨v, found, stays, -⟩ := eligible.eligible ⟨0, keyData, 0⟩ (by decide +kernel)
  have : v = pendingSource := by
    simpa [heze] using found.symm
  subst this
  exact absurd stays (by decide)

#print axioms not_eligible

end EthLib.Consensus.MergeSelfControl
