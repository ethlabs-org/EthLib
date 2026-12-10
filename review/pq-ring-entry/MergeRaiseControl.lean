import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Transition.UpgradeMerge

/-!
# The PQ merge raises the effective balance of an exiting or slashed target

**Arbitrary-state control**, not a run from genesis and not a reachable-run counterexample.

It backs the ring MAJOR of L6's review of upstream LV parts 59–61 (#13/7570916127).

`mergeConsolidationEntry` checks the target's key, its credentials and its address.

It checks neither the target's exit nor its slashing (UpgradeMerge.lean, fork.md :145–206).

So a target that is exiting, or slashed, takes the source's balance.

`setTargetEffectiveBalance` then sets its effective balance from that balance.

The state `heze slashed` is a constructed minimal Heze state at slot 80, epoch 10.

- Validator 0 is the target: compounding, registered, exiting at epoch 20, active at epoch 10.
  It is slashed when `slashed` is.
  It has a balance of 3000 ETH and an effective balance of 2048 ETH, the default cap.
- Validator 1 is the source: the same address, and a consolidation entry naming the target's key.
  It has a balance of 32 ETH.

After the merge the target has an effective balance of 3032 ETH.

Its exit and its slashed flag stay.

So a step that keeps each effective balance across the upgrade fails on our line.

Upstream's `migrated_facts` states such a step for its EIP-8530 upgrade.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.MergeRaiseControl

open Base Uint64 Serialization.Ssz

/-- Compounding credentials that name the address `10…10`. -/
def credentials : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then 2 else if i.val < 12 then 0 else 10

/-- The target: active at epoch 10 and exiting at epoch 20, at the default cap of 2048 ETH. -/
def target (slashed : Bool) : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, credentials, 2048000000000, slashed, 0, 0, 20, 276⟩

/-- The source: active, with no exit. -/
def source : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, credentials, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The key registration of the target. -/
def keyData : Vector UInt8 64 := Vector.replicate 64 3

/-- Consolidation PQ data that names the key of the target. -/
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

/-- A closed Heze state at slot 80, epoch 10: the target is exiting, and slashed when `slashed` is.

The source registered a consolidation entry that names the target's key. -/
def heze (slashed : Bool) : BeaconState Preset.minimal .hegota where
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
  validators := .ofData #[target slashed, source] (fun h => absurd h (by decide))
  balances := ⟨#[3000000000000, 32000000000], fun h => absurd h (by decide)⟩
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
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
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

/-- The target, before the merge, of the effective balance, exit and slashed flag. -/
def targetView (s : BeaconState Preset.minimal .hegota) : Option (Gwei × Epoch × Bool) :=
  s.validators.data[0]?.map fun v => (v.effectiveBalance, v.exitEpoch, v.slashed)

/-- Before the merge the target is at 2048 ETH, exiting at epoch 20, and active at epoch 10. -/
theorem before_merge (slashed : Bool) :
    targetView (heze slashed) = some (2048000000000, 20, slashed) ∧
      isActiveValidator (target slashed) (getCurrentEpoch (heze slashed)) = true := by
  cases slashed <;> decide +kernel

#print axioms before_merge

/-- An exiting, unslashed target goes from 2048 to 3032 ETH, and keeps its exit. -/
theorem merge_raises_exiting :
    (mergeConsolidationRegistrations (heze false)).map targetView =
      .ok (some (3032000000000, 20, false)) := by
  decide +kernel

#print axioms merge_raises_exiting

/-- A slashed, exiting target goes from 2048 to 3032 ETH, and stays slashed with its exit. -/
theorem merge_raises_slashed :
    (mergeConsolidationRegistrations (heze true)).map targetView =
      .ok (some (3032000000000, 20, true)) := by
  decide +kernel

#print axioms merge_raises_slashed

end EthLib.Consensus.MergeRaiseControl
