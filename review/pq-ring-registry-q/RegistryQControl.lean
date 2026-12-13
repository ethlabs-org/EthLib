import EthLib.Consensus.Transition.StateTransition

/-!
# From spec 0272625d3, the PQ registry pass can activate a validator with no eligibility epoch

Arbitrary-state control for the registry stage of the ring, on the minimal preset and config.

The ring here is spec 0272625d3, which runs the Electra pass at PQ.

It uses one constructed PQ state `s0` at epoch 10.

It is not a run from genesis: on a run the finalized epoch stays below `FAR_FUTURE_EPOCH`.

Validator 0 has 16 ETH, below `MIN_ACTIVATION_BALANCE`, so it never joins the queue.

It has neither an eligibility nor an activation epoch.

Validator 1 is active with 32 ETH.

The finalized epoch is `FAR_FUTURE_EPOCH`, so `isEligibleForActivation` holds for validator 0.

- `entry_breaks_q`: Q holds at `s0`.
  Visit validator 0 with the activation epoch 0.
  After the visit validator 0 has activation epoch 0 and eligibility epoch FAR, so Q fails.
  This refutes `eligibleKept_updateRegistryEntryElectra` (PQ, no premise) at `s0`.
- `registry_breaks_q`: the whole registry stage also breaks Q at `s0`.
  This refutes `eligibleKept_processRegistryUpdates`.
  It also refutes `activatedEligible_processRegistryUpdates_pq`.
- `registry_keeps_q_of_finalized`: with the finalized epoch 8, the same stage keeps Q.
-/

namespace EthLib.Consensus.RegistryQControl

open Base Uint64 Serialization.Ssz

/-- Q for one validator: an activation epoch needs an eligibility epoch. -/
def assignedEligible (v : Validator) : Bool :=
  v.activationEpoch == FAR_FUTURE_EPOCH || v.activationEligibilityEpoch != FAR_FUTURE_EPOCH

/-- Q for a state. -/
def activatedEligible (s : BeaconState Preset.minimal .pq) : Bool :=
  s.validators.data.all assignedEligible

/-- A validator with 16 ETH and no eligibility, activation or exit epoch. -/
def waiting : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 16000000000, false, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- An active validator with 32 ETH. -/
def seated : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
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

/-- A PQ state at slot 80, epoch 10, with finalized epoch FAR: validator 0 waits unqueued. -/
def s0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[waiting, seated] (fun h => absurd h (by decide))
  balances := ⟨#[16000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨FAR_FUTURE_EPOCH, Vector.replicate 32 0⟩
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
    ⟨#[⟨0, Vector.replicate 64 1⟩, ⟨1, Vector.replicate 64 2⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0

/-- Q at a result, or `false` on an error. -/
def qAfter {ε : Type} : Except ε (BeaconState Preset.minimal .pq) → Bool
  | .ok t => activatedEligible t
  | .error _ => false

/-- Validator 0 after a step: an activation epoch below FAR and the eligibility epoch FAR. -/
def activatedWithoutEligibility {ε : Type} : Except ε (BeaconState Preset.minimal .pq) → Bool
  | .ok t => match t.validators.data[0]? with
    | some v =>
      v.activationEpoch != FAR_FUTURE_EPOCH && v.activationEligibilityEpoch == FAR_FUTURE_EPOCH
    | none => false
  | .error _ => false

/-- Q holds at `s0`, and the visit of validator 0 with the activation epoch 0 breaks it. -/
theorem entry_breaks_q :
    activatedEligible s0 = true ∧ s0.finalizedCheckpoint.epoch = FAR_FUTURE_EPOCH ∧
      activatedWithoutEligibility (updateRegistryEntryElectra Config.minimal 0 s0 0) = true ∧
      qAfter (updateRegistryEntryElectra Config.minimal 0 s0 0) = false := by
  decide +kernel

#print axioms entry_breaks_q

/-- The registry stage at `s0` breaks Q. -/
theorem registry_breaks_q :
    activatedWithoutEligibility (processRegistryUpdates Config.minimal s0) = true ∧
      qAfter (processRegistryUpdates Config.minimal s0) = false := by
  decide +kernel

#print axioms registry_breaks_q

/-- `s0` with a finalized epoch of 8. -/
def s1 : BeaconState Preset.minimal .pq :=
  { s0 with finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩ }

/-- With a finalized epoch below FAR, the same stage keeps Q. -/
theorem registry_keeps_q_of_finalized :
    activatedEligible s1 = true ∧ qAfter (processRegistryUpdates Config.minimal s1) = true := by
  decide +kernel

#print axioms registry_keeps_q_of_finalized

end EthLib.Consensus.RegistryQControl
