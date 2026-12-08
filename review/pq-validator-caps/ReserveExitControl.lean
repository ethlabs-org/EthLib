module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations

/-!
# A reserve exit rewrites an assigned exit at PQ

Arbitrary-state control: one constructed PQ state `c0` at epoch 10, on the minimal preset, with
`PQ_FORK_EPOCH := 9`. It is not a run from genesis.

Validator 0 is an unscheduled reserve validator: activation `FAR_FUTURE_EPOCH`, eligibility 5,
exit and withdrawable epoch 14, and it is slashed.
Its full withdrawal request succeeds, and `initiateReserveExit` writes exit and withdrawable
epoch 11.

`ValidatorStep`'s `CapStep` asks, for every successful step and every validator:
- `frozen`: an assigned exit epoch stays the same;
- `withdrawal.1`: a slashed validator with an assigned exit keeps its withdrawable epoch.

`reserveExit_breaks_capStep` refutes both for one successful `processWithdrawalRequest`.
So `CapStep.withdrawalRequest`, and through it `CapStep.block`, `CapStep.processBlock` and
`CapStep.run`, cannot keep their statements at PQ.

The same reserve exit without the slashed flag is the control of `BlockControl.lean`
(`reserveExitA`, `stepA`), which refutes `frozen` only.
-/

namespace EthLib.Consensus.PqReserveExitControl

open Base Uint64 Serialization.Ssz

/-- The minimal configuration, with PQ from epoch 9 and no wait before an exit request. -/
def controlConfig : Config :=
  { Config.minimal with PQ_FORK_EPOCH := 9, SHARD_COMMITTEE_PERIOD := 0 }

/-- A slashed, compounding, unscheduled reserve validator with exit and withdrawal 14. -/
def reserveRecord : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 32000000000, true, 5, FAR_FUTURE_EPOCH, 14,
    14⟩

/-- The full withdrawal request of the reserve validator, from its credentials' address. -/
def reserveRequest : WithdrawalRequest :=
  ⟨Vector.replicate 20 2, ⟨Vector.replicate 48 7⟩, 0⟩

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

/-- A closed PQ state at slot 80, epoch 10, whose only validator is the reserve validator. -/
def c0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[reserveRecord] (fun h => absurd h (by decide))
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

/-- The reserve validator after its reserve exit: exit and withdrawal 11. -/
def reserveExited : Validator := { reserveRecord with exitEpoch := 11, withdrawableEpoch := 11 }

/-- The state after the reserve exit. -/
def cA : BeaconState Preset.minimal .pq := c0.putValidator 0 (by decide) reserveExited

/-- The reserve exit of validator 0 succeeds and writes 11/11. -/
theorem reserveExitA :
    PqDeposits.initiateReserveExit controlConfig.PQ_FORK_EPOCH c0 0 = .ok (cA, true) := by
  have read : getValidator c0 0 = .ok reserveRecord := rfl
  have epoch : getCurrentEpoch c0 = 10 := rfl
  unfold PqDeposits.initiateReserveExit
  rw [read, epoch]
  rfl

section Steps

variable {preset : Preset} {fork : Fork} {config : Config}

/-- Arbitrary-state (copied from `BlockControl.lean`): from PQ, a full withdrawal request
from the credentials' address of a reserve validator returns the state of its reserve exit. -/
theorem processWithdrawalRequest_of_reserveExit {electra : .pectra ≤ fork} (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (full : request.amount = FULL_EXIT_REQUEST_AMOUNT)
    {position : Fin s.validators.data.size}
    (located : findValidatorByPubkey s request.validatorPubkey = some position)
    {index : ValidatorIndex} (checked : ofNatChecked position.val = .ok index)
    (credentials : (hasExecutionWithdrawalCredential s.validators.data[position] &&
      credentialAddress s.validators.data[position].withdrawalCredentials ==
        request.sourceAddress) = true)
    (exited : PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s index = .ok (t, true)) :
    processWithdrawalRequest config s electra request = .ok t := by
  have lifted : liftAccessor (liftArith (ofNatChecked position.val)) =
      (.ok index : Except TransitionError ValidatorIndex) := by
    simp [liftAccessor, liftArith, checked, Except.mapError]
  have reserve : liftAccessor (PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s index) =
      (.ok (t, true) : Except TransitionError _) := by
    simp [liftAccessor, exited, Except.mapError]
  unfold processWithdrawalRequest
  simp only [full, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, located, bind, Except.bind, lifted, credentials, Bool.not_true, pq,
    decide_true, Bool.true_and, reserve, pure, Except.pure]

end Steps

/-- The full withdrawal request of validator 0 returns the state of its reserve exit. -/
theorem stepA : processWithdrawalRequest controlConfig c0 (by decide) reserveRequest = .ok cA :=
  processWithdrawalRequest_of_reserveExit (by decide) rfl
    (position := ⟨0, by decide⟩)
    (Array.findFinIdx?_eq_some_iff.mpr ⟨by decide, fun j lt => absurd lt (Nat.not_lt_zero _)⟩)
    rfl (by decide) reserveExitA

/-- Arbitrary-state: one successful withdrawal request at PQ moves the assigned exit epoch of a
slashed validator from 14 to 11, and its withdrawable epoch from 14 to 11. -/
theorem reserveExit_breaks_capStep :
    processWithdrawalRequest controlConfig c0 (by decide) reserveRequest = .ok cA ∧
      c0.validators.data[0]? = some reserveRecord ∧
      cA.validators.data[0]? = some reserveExited ∧
      reserveRecord.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ reserveRecord.slashed = true ∧
      reserveExited.exitEpoch ≠ reserveRecord.exitEpoch ∧
      reserveExited.withdrawableEpoch ≠ reserveRecord.withdrawableEpoch :=
  ⟨stepA, rfl, rfl, by decide, rfl, by decide, by decide⟩

#print axioms reserveExit_breaks_capStep

end EthLib.Consensus.PqReserveExitControl
