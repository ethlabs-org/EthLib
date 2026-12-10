import EthLib.Consensus.AttestingSets

/-!
# From PQ a member of an attesting set need not be active

Arbitrary-state control for ExitReserveBound on pq-ring.

It reuses the state of `review/pq-ring-receiver-exits/OrbitRedrawControl.lean`.

`source` is a constructed minimal PQ state at slot 80, epoch 10, not a run from genesis.

Its ring holds the set of epoch 10 with core `[0]` and orbit `[1]`.

Validator 1 activates at epoch 11 and exits at epoch 12.

- `attesting_not_active`: validator 1 attests at epoch 10 and is not active there.
  This refuted `active_of_attestingAtFork`, which r936 drops.
- `window_not_activated`: validator 1 exits at 12, in the window `10 < 12 ≤ 10 + 2`.
  So it is in `exitWindow source 2`, but it activates at 11, after the epoch 10.
  This refuted the old activation conjunct of `mem_exitWindow`.
  r936 moves it to `mem_exitWindow_activated`, which takes `AttestingSetsActive`.

A run keeps the members of its attesting sets active only under a lookahead bound.

That bound is `MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD` (`Run.attestingSetsWellFormed`).

So this control does not refute the two statements on a reached run with such a preset.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.AttesterActivityControl

open Base Uint64 Serialization.Ssz

/-- An attesting set of `epoch` with the given core and orbit, drawn from one candidate. -/
def setOf (epoch : Epoch) (core orbit : List ValidatorIndex) : AttestingSet Preset.minimal :=
  ⟨epoch, ⟨core.toArray.extract 0 1, by simp; exact Nat.le_trans (Nat.min_le_left _ _) (by decide)⟩,
    ⟨orbit.toArray.extract 0 1, by simp; exact Nat.le_trans (Nat.min_le_left _ _) (by decide)⟩, 1⟩

/-- An active, non-exiting validator with effective balance `b` Gwei and a fixed key byte. -/
def validatorWith (key : UInt8) (b : Gwei) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 32 2, b, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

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
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- Validator 1: activated at epoch 11, after the source's epoch 10, with its exit at epoch 12. -/
def entrant : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 11, 12, 20⟩

/-- The source: a PQ state at slot 80, epoch 10, whose epoch-10 orbit holds validator 1. -/
def source : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[validatorWith 7 32000000000, entrant,
    validatorWith 9 32000000000] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 32000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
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
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ =>
    ⟨#[⟨0, Vector.replicate 64 1⟩, ⟨1, Vector.replicate 64 2⟩, ⟨2, Vector.replicate 64 3⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => #v[setOf 12 [] [], setOf 10 [0] [1], setOf 11 [0] [2]]
  coreEntryBalance := fun _ => 0

/-- The source holds the set of epoch 10. -/
theorem reads : getAttestingSet source (by decide) 10 = .ok (setOf 10 [0] [1]) := by
  have one : (getAttestingSet source (by decide) 10).toOption = some (setOf 10 [0] [1]) := by
    decide +kernel
  revert one
  cases getAttestingSet source (by decide) 10 <;> simp [Except.toOption]

/-- Validator 1 attests at epoch 10 and is not active there. -/
theorem attesting_not_active :
    source.validators.data[1]? = some entrant ∧
      (1 : ValidatorIndex) ∈ getActiveValidatorIndices source 10 ∧
      isAttestingAtFork source 1 entrant 10 = true ∧
      isActiveValidator entrant 10 = false := by
  have pq : Fork.pq ≤ Fork.pq := by decide
  have member : (1 : ValidatorIndex) ∈ getActiveValidatorIndices source 10 := by
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, reads, AttestingSet.members,
      List.mem_mergeSort, setOf]
    decide
  refine ⟨by decide +kernel, member, ?_, by decide +kernel⟩
  simp only [isAttestingAtFork, pq, ↓reduceDIte]
  exact List.elem_eq_true_of_mem member

#print axioms attesting_not_active

/-- Validator 1 exits in the two epochs after the source's epoch 10, and activates after it. -/
theorem window_not_activated :
    getCurrentEpoch source = 10 ∧ entrant.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch source).toNat < entrant.exitEpoch.toNat ∧
      entrant.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + 2 ∧
      ¬ entrant.activationEpoch.toNat ≤ (getCurrentEpoch source).toNat := by
  decide +kernel

#print axioms window_not_activated

end EthLib.Consensus.AttesterActivityControl
