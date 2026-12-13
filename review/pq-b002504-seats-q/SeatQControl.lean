import EthLib.Consensus.Transition.StateTransition
import Mathlib.Data.List.Sort

/-!
# From the D order, the PQ seat pass can activate a validator with no eligibility epoch

Arbitrary-state control for the `.seats` stage of the b002504af epoch order (#13 r483).

It runs on the minimal preset and config, with one constructed PQ state `s0` at epoch 10.

It is not a run from genesis.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.

The sorts are rewritten to insertion sorts, which the kernel reduces.

Validator 0 is registered and funded (32 ETH).

It has neither an eligibility nor an activation epoch.

Neither does a validator that a deposit of the epoch creates and registers.

Validators 1 and 2 hold seats, with 32 and 2048 ETH, so the churn is 65 ETH.

They exit at epoch 100, so they keep their seats and are no candidates.

So validator 0 is the only candidate, which keeps the sort trivial.

The finalized epoch is `FAR_FUTURE_EPOCH`.

- `seats_breaks_q`: Q holds at `s0`.
  After the seat pass validator 0 has an activation epoch below FAR.
  Its eligibility epoch is still FAR.
  So Q fails after the pass.
- `seats_keeps_q_of_finalized`: with the finalized epoch 0, validator 0 is no candidate.
  So with that finalized epoch the same pass keeps Q.
-/

namespace EthLib.Consensus.SeatQControl

open Base Uint64 Serialization.Ssz

/-- Q for one validator: an activation epoch needs an eligibility epoch. -/
def assignedEligible (v : Validator) : Bool :=
  v.activationEpoch == FAR_FUTURE_EPOCH || v.activationEligibilityEpoch != FAR_FUTURE_EPOCH

/-- Q for a state. -/
def activatedEligible (s : BeaconState Preset.minimal .pq) : Bool :=
  s.validators.data.all assignedEligible

/-- A registered, funded validator with no eligibility epoch and no activation epoch. -/
def entrant : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 32000000000, false, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A seated validator with 32 ETH, exiting at epoch 100.

So it keeps its seat but is no candidate. -/
def small : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, 100, 356⟩

/-- A seated validator with 2048 ETH, exiting at epoch 100. -/
def large : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 2048000000000, false, 0, 0, 100, 356⟩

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

/-- A PQ state at slot 80, epoch 10, with finalized epoch FAR: entrant 0 and two seats. -/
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
  validators := .ofData #[entrant, small, large] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 32000000000, 2048000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨FAR_FUTURE_EPOCH, Vector.replicate 32 0⟩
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
  validatorPqRegistrations := fun _ => ⟨#[⟨0, Vector.replicate 64 0⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[⟨1, 0, FAR_FUTURE_EPOCH⟩, ⟨2, 0, FAR_FUTURE_EPOCH⟩]⟩

/-- The `.seats` stage: the prune, the seat updates, then the exits of unseated entrants. -/
def seats (s : BeaconState Preset.minimal .pq) :
    Except AccessorError (BeaconState Preset.minimal .pq) := do
  let s ← pruneAttesterRecords s (by decide)
  let s ← processSeatUpdates Config.minimal s (by decide)
  exitUnseatedEntrants Config.minimal s (by decide)

/-- Q at a result, or `false` on an error. -/
def qAfter : Except AccessorError (BeaconState Preset.minimal .pq) → Bool
  | .ok t => activatedEligible t
  | .error _ => false

/-- Validator 0 after the stage: its activation epoch is below FAR, its eligibility is FAR. -/
def seatedWithoutEligibility : Except AccessorError (BeaconState Preset.minimal .pq) → Bool
  | .ok t => match t.validators.data[0]? with
    | some v =>
      v.activationEpoch != FAR_FUTURE_EPOCH && v.activationEligibilityEpoch == FAR_FUTURE_EPOCH
    | none => false
  | .error _ => false

/-- The prune keeps every record of `s0`: no record and no holder has left by epoch 9. -/
theorem prune_s0 : pruneAttesterRecords s0 (by decide) = .ok s0 := by
  simp only [pruneAttesterRecords]
  rfl

/-- The seat candidates of `s0`: only validator 0, since the finalized epoch is FAR. -/
theorem candidates_s0 : ((List.range s0.validators.data.size).map (·.toUInt64)).filter
    (isSeatCandidate s0 (by decide)) = [0] := by decide +kernel

/-- Q holds at `s0`, and its finalized epoch is FAR.

The seat pass seats validator 0 with an activation epoch below FAR and no eligibility epoch.

So Q fails after it. -/
theorem seats_breaks_q :
    activatedEligible s0 = true ∧ s0.finalizedCheckpoint.epoch = FAR_FUTURE_EPOCH ∧
      seatedWithoutEligibility (seats s0) = true ∧ qAfter (seats s0) = false := by
  refine ⟨by decide +kernel, rfl, ?_, ?_⟩ <;>
  · simp only [seats, prune_s0, bind, Except.bind, processSeatUpdates, getTopSeatCandidates,
      candidates_s0, List.mergeSort_singleton, getConsolidationChurnLimit, getTotalActiveBalance,
      getActiveValidatorIndicesChecked, getActiveValidatorIndices, moveToAttestingSet,
      computeConsolidationEpochAndUpdateChurn, getSeatEffectiveBalance,
      List.mergeSort_eq_insertionSort]
    decide +kernel

#print axioms seats_breaks_q

/-- `s0` with a finalized epoch of 0. -/
def s1 : BeaconState Preset.minimal .pq :=
  { s0 with finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩ }

/-- With the finalized epoch 0, validator 0 is no seat candidate. -/
theorem candidates_s1 : ((List.range s1.validators.data.size).map (·.toUInt64)).filter
    (isSeatCandidate s1 (by decide)) = [] := by decide +kernel

/-- With a finalized epoch below FAR, the same pass seats nobody and keeps Q. -/
theorem seats_keeps_q_of_finalized : qAfter (seats s1) = true := by
  simp only [seats, processSeatUpdates, getTopSeatCandidates, getConsolidationChurnLimit,
    getTotalActiveBalance, getActiveValidatorIndicesChecked, getActiveValidatorIndices,
    List.mergeSort_eq_insertionSort]
  decide +kernel

#print axioms seats_keeps_q_of_finalized

end EthLib.Consensus.SeatQControl
