import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Consensus.Transition.Requests

/-!
# From PQ the effective balance falls below a floor that the balance keeps

Arbitrary-state control for `Run.effectiveAt_ge_of_balanceFloor` and the forms of r578.
One constructed PQ state at epoch 10, on the minimal preset. It is not a run from genesis.

Validator 0, V: compounding, with a stored maximum of 64 ETH, active, seated (its first record has
no attester exit). It has an effective balance of 100 ETH and a balance of 102 ETH. Before PQ its
cap is 2048 ETH, from PQ it is the stored maximum.

This is a lemma-level obstruction, not a refutation of the old run theorem. The state's stored
maximum is already below the reference, so it fails the old starting-cap premise. The control runs
the update and the switch directly, not as a run that crosses into PQ. Whether a reachable run
breaks the old floor is open.

- `floor_breaks`: the reference is 100 ETH. The balance of 102 ETH is above it, and so is the
  effective balance of 100 ETH. The update leaves the upward band and sets the effective balance to
  64 ETH, the cap of a seated validator, so the old conclusion fails.
- `cap_rises_after`: `switchToCompoundingValidator` then raises V's stored maximum to 8192 ETH and
  keeps its effective balance at 64 ETH. So `min reference (the stored maximum at the last state)`
  is 100 ETH, above 64 ETH, and the r578 form fails too. The floor needs the smallest cap that an
  update read on the way.
-/

namespace EthLib.Consensus.FloorCapControl

open Base Uint64 Serialization.Ssz

/-! ## A base PQ state, as in `HandoverRaiseControl` -/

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


/-- Compounding credentials that store 64 increments, a maximum of 64 ETH. -/
def storedCredentials : Bytes32 :=
  (Vector.replicate 32 (0 : UInt8)).set 0 2 |>.set 1 64

/-- V: compounding with a stored maximum of 64 ETH, active from genesis, not exiting, 100 ETH. -/
def seated : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, storedCredentials, 100000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The PQ state at slot 80 with V seated and a balance of 102 ETH. -/
def f0 : BeaconState Preset.minimal .pq :=
  { p0 with
    validators := .ofData #[seated] (fun h => absurd h (by decide))
    balances := ⟨#[102000000000], fun h => absurd h (by decide)⟩
    previousEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
    currentEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
    inactivityScores := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
    pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
    attesterRecords := fun _ => ⟨#[⟨0, 0, FAR_FUTURE_EPOCH⟩]⟩ }

/-- What the control reads of V: its balance, effective balance and stored maximum. -/
def readV (state : BeaconState Preset.minimal .pq) : Option (Gwei × Gwei × Gwei) := do
  let validator ← state.validators.data[0]?
  return (← state.balances.data[0]?, validator.effectiveBalance,
    withdrawalMaxEffectiveBalance Preset.minimal .pq validator)

/-- V holds a seat, its stored maximum is 64 ETH, and the update lowers it from 100 ETH to 64 ETH
while its balance stays at 102 ETH, above the 100 ETH floor. -/
theorem floor_breaks :
    hasSeat f0 (by decide) 0 = true ∧
      readV f0 = some (102000000000, 100000000000, 64000000000) ∧
      (processEffectiveBalanceUpdates f0).map readV =
        .ok (some (102000000000, 64000000000, 64000000000)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processEffectiveBalanceUpdates f0).map readV with
      | .ok x => decide (x = some (102000000000, 64000000000, 64000000000))
      | .error _ => false) = true := by
    decide +kernel
  revert h
  cases (processEffectiveBalanceUpdates f0).map readV <;> simp

#print axioms floor_breaks

/-- After the update, a switch to compounding raises V's stored maximum to 8192 ETH and keeps its
effective balance at 64 ETH. -/
theorem cap_rises_after :
    ((processEffectiveBalanceUpdates f0).toOption.map fun updated =>
        (switchToCompoundingValidator updated (by decide) 0).map readV) =
      some (.ok (some (102000000000, 64000000000, 8192000000000))) := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processEffectiveBalanceUpdates f0).toOption.map fun updated =>
        (switchToCompoundingValidator updated (by decide) 0).map readV with
      | some (.ok x) => decide (x = some (102000000000, 64000000000, 8192000000000))
      | _ => false) = true := by
    decide +kernel
  revert h
  cases (processEffectiveBalanceUpdates f0).toOption.map fun updated =>
      (switchToCompoundingValidator updated (by decide) 0).map readV with
  | none => simp
  | some r => cases r <;> simp

#print axioms cap_rises_after

end EthLib.Consensus.FloorCapControl
