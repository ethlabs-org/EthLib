import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Transition.EpochPending
import EthLib.Consensus.Transition.EpochUpdates

/-!
# From PQ a consolidation raises a seatless handover holder from 32 ETH to 8192 ETH

Arbitrary-state control for the handover form `risesHandover` of the receiver row.

It says that a replaced seat holder's effective balance at the source is at most a sum.

The sum is its effective balance at the handover plus `R`.

One constructed PQ state `p0` at slot 80, epoch 10, on the minimal preset.

It is not a run from genesis.

- Validator 0, the holder H: compounding, with a stored maximum of 8192 ETH, active, not exiting.

  H has a 32 ETH balance and effective balance.

  Its first attester record joins at epoch 0 and leaves at epoch 10.

  That is the shape `replaceAttestingValidator` leaves.

  It writes the attester exit epoch of the replaced record, not the validator's exit epoch.

  The record attests at the previous epoch 9, so pruning against the previous epoch keeps it.

- Validator 1, the source S: 8160 ETH balance and effective balance.

  S has exit epoch 5 and withdrawable epoch 9.
- One pending consolidation moves S to H.

`holder_reserve_seatless` shows that H holds a handed-over record.

It also shows that H is in the reserve at epoch 10 and holds no seat.

`handover_raised_to_8192` takes one `processPendingConsolidations`.

It shows that the step raises H's effective balance from 32 ETH to 8192 ETH.

The raise is by `increaseFrozenEffectiveBalance`.

Suppose H had 32 ETH at its handover.

Then `risesHandover` needs `R ≥ 8160 ETH`, which is `MAX_EFFECTIVE_BALANCE_PQ - 32 ETH`.
-/

namespace EthLib.Consensus.HandoverRaiseControl

open Base Uint64 Serialization.Ssz

/-- Compounding credentials whose bytes 1 and 2 store 8192 increments, a maximum of 8192 ETH. -/
def maxCredentials : Bytes32 :=
  (Vector.replicate 32 (0 : UInt8)).set 0 2 |>.set 2 0x20

/-- The holder H: compounding with an 8192 ETH maximum, active from genesis, not exiting. -/
def holder : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, maxCredentials, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The source S: 8160 ETH, exit epoch 5, withdrawable epoch 9. -/
def source : Validator :=
  ⟨⟨Vector.replicate 48 2⟩, maxCredentials, 8160000000000, false, 0, 0, 5, 9⟩

/-- H's first attester record after the handover: it joins at 0 and leaves at 10. -/
def handedOver : AttesterRecord := ⟨0, 0, 10⟩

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
  blobKzgCommitments := ⟨#[], by decide⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The PQ state at slot 80 with H, S, H's handed-over record and the consolidation of S into H.
-/
def p0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[holder, source] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 8160000000000], fun h => absurd h (by decide)⟩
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
  pendingConsolidations := fun _ => ⟨#[⟨1, 0⟩], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], by decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[handedOver]⟩

/-- H's first record has a finite attester exit epoch, 10.

H attested at the previous epoch 9; at epoch 10 it is in the reserve and holds no seat.

Its maximum is 8192 ETH. -/
theorem holder_reserve_seatless :
    getAttesterRecord? p0 (by decide) 0 = some handedOver ∧
      handedOver.attesterExitEpoch ≠ FAR_FUTURE_EPOCH ∧
      isAttestingValidator p0 (by decide) 0 9 = true ∧
      getCurrentEpoch p0 = 10 ∧
      isReserveValidator p0 (by decide) 0 10 = true ∧
      hasSeat p0 (by decide) 0 = false ∧
      withdrawalMaxEffectiveBalance Preset.minimal .pq holder = 8192000000000 := by
  decide +kernel

#print axioms holder_reserve_seatless

/-- The effective balance of H, read after a step. -/
def holderEffective (state : BeaconState Preset.minimal .pq) : Option Gwei :=
  state.validators.data[0]?.map (·.effectiveBalance)

/-- One pass of the pending consolidations raises H's effective balance from 32 ETH to 8192 ETH.
-/
theorem handover_raised_to_8192 :
    holderEffective p0 = some 32000000000 ∧
      (processPendingConsolidations p0 (by decide)).map holderEffective =
        .ok (some 8192000000000) := by
  refine ⟨rfl, ?_⟩
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processPendingConsolidations p0 (by decide)).map holderEffective with
      | .ok x => decide (x = some 8192000000000) | .error _ => false) = true := by
    decide +kernel
  revert h
  cases (processPendingConsolidations p0 (by decide)).map holderEffective <;> simp

#print axioms handover_raised_to_8192

/-! ## A withdrawn holder rises through a deposit

The guard `c < handover.epoch` alone does not make `risesHandover` hold with `R = 0`.

A handed-over holder still attests until its record ends, so it may exit voluntarily before then.

Suppose the consolidation epoch that ends its record is far enough away.

Then it can be withdrawn before that epoch.

A deposit to a withdrawn validator is credited outside the churn.

The holder is then not active, so its update cap is its maximum and not its effective balance.

`q0` is that last epoch: a PQ state at epoch 10.

In it W, validator 0, exited at epoch 5 and is withdrawn from epoch 9.

The sweep has already taken its balance, so W has 0 ETH balance and effective balance.

Pruning has removed its record.

A pending deposit of 2048 ETH names W's key.

Validator 1, A, is a seated attester that keeps the active total above 0.

`withdrawn_holder_rises` runs the pending deposits, then the effective balance update.

W ends with 2048 ETH of effective balance while it is not active.

Take a run whose handover of W books its charge at 32 ETH.

Let the end of W's record be after epoch 10.

That run breaks the guarded premise with `R = 0`.

That run is reasoned from the rules; this control checks only its last epoch.
-/

/-- Compounding credentials with no stored maximum, so the maximum is 2048 ETH. -/
def plainCompounding : Bytes32 := (Vector.replicate 32 (0 : UInt8)).set 0 2

/-- The withdrawn holder W: exit epoch 5, withdrawable epoch 9, no balance. -/
def withdrawn : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, plainCompounding, 0, false, 0, 0, 5, 9⟩

/-- A seated attester with 32 ETH. -/
def attester : Validator :=
  ⟨⟨Vector.replicate 48 3⟩, plainCompounding, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- A deposit of 2048 ETH to W's key, from the genesis slot. -/
def topUp : PendingDeposit :=
  ⟨⟨Vector.replicate 48 1⟩, plainCompounding, 2048000000000, Vector.replicate 96 0, 0⟩

/-- The PQ state at slot 80 with W, A, A's seat and the deposit to W, with epoch 10 finalized. -/
def q0 : BeaconState Preset.minimal .pq :=
  { p0 with
    validators := .ofData #[withdrawn, attester] (fun h => absurd h (by decide))
    balances := ⟨#[0, 32000000000], fun h => absurd h (by decide)⟩
    finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
    pendingDeposits := fun _ => ⟨#[topUp], fun h => absurd h (by decide)⟩
    pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
    attesterRecords := fun _ => ⟨#[⟨1, 0, FAR_FUTURE_EPOCH⟩]⟩ }

/-- What the control reads of W.

It reads its balance, its effective balance, and whether it is active at epoch 10. -/
def readWithdrawn (state : BeaconState Preset.minimal .pq) : Option (Gwei × Gwei × Bool) := do
  let validator ← state.validators.data[0]?
  return (← state.balances.data[0]?, validator.effectiveBalance, isActiveValidator validator 10)

/-- W starts at 0 ETH, and the deposit credits 2048 ETH.

The update raises W's effective balance to 2048 ETH while W is not active. -/
theorem withdrawn_holder_rises :
    readWithdrawn q0 = some (0, 0, false) ∧
      (processPendingDeposits Config.minimal .bls q0 (by decide) >>=
          processEffectiveBalanceUpdates).map readWithdrawn =
        .ok (some (2048000000000, 2048000000000, false)) := by
  refine ⟨by decide +kernel, ?_⟩
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processPendingDeposits Config.minimal .bls q0 (by decide) >>=
        processEffectiveBalanceUpdates).map readWithdrawn with
      | .ok x => decide (x = some (2048000000000, 2048000000000, false))
      | .error _ => false) = true := by
    decide +kernel
  revert h
  cases (processPendingDeposits Config.minimal .bls q0 (by decide) >>=
      processEffectiveBalanceUpdates).map readWithdrawn <;> simp

#print axioms withdrawn_holder_rises

end EthLib.Consensus.HandoverRaiseControl
